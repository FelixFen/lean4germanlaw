import { existsSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { gunzipSync } from 'node:zlib';
import registry from '../data/laws.json';
import type { LawAudit } from './audit-model';
import { coverageOf, type CaseStudy, type CoverageRow, type Entry, type Law, type LawIndex } from './model';

type Locator = string | number | null;

export interface ReportStatement {
  id: string;
  absatz: Locator;
  satz: Locator;
  nummer: Locator;
  excerpt: string;
  status: string;
  leanRules: string[];
  leanTheorems: string[];
  caseIds: string[];
}

export interface ReportPackage {
  id: string;
  title: string;
  leanModule: string;
  limits: string[];
  sections: { paragraph: string; xmlDocumentId: string; statements: ReportStatement[] }[];
}

interface PackageReport {
  normSet: string;
  sourceSha256: string;
  paragraphCoverage: CoverageRow[];
  packages: ReportPackage[];
}

interface InventoryRow {
  kind: string;
  book: number;
  label: string;
  paragraphKey: string;
  xmlId: string;
  title: string;
  text: string;
  sourceStatus: string;
}

interface Chapter {
  book: string;
  title: string;
  provisions: { paragraph?: string; title: string; text?: string; xmlDocumentId: string; status: string }[];
}

type Inventory = { source: { id: string }; rows: InventoryRow[] } |
  { normSet: string; books: Record<string, string>; chapters: Chapter[] };

interface CorpusSource {
  inventory: Inventory;
  report: PackageReport;
  revision?: string;
}

type LiveReports = { inventory: string; packages: string; caseArchive: string };

interface LawSource {
  archive?: string;
  liveReports?: LiveReports;
  inventory?: string;
  packages?: string;
  versions?: string;
  promulgation?: string;
  caseArchive?: string;
  timelines?: Record<string, string>;
  audits?: { report: string; config: string; source?: { repository: string; ref: string } }[];
}

export interface ProvisionData {
  law: Law;
  section: string;
  title: string;
  text: string;
  documentId: string;
  book: string;
  division: string;
  snapshot: string;
  sourceSha256: string;
  revision?: string;
  models: { id: string; title: string; leanModule: string; relatedSections: string[]; statements: ReportStatement[] }[];
}

const cached = new Map<Law, ReturnType<typeof loadCorpus>>();
const lawSources: Record<Law, LawSource> = registry;

export function readLawFile<T>(path: string): T {
  const bytes = readFileSync(resolve(process.cwd(), '..', path));
  return JSON.parse((path.endsWith('.gz') ? gunzipSync(bytes) : bytes).toString());
}

export function amendmentSources(law: Law) {
  const { versions, promulgation } = lawSources[law];
  return { versions, promulgation };
}

function liveReportsFor(law: Law) {
  const reports = lawSources[law].liveReports;
  if (!reports) return;
  const available = Object.values(reports).filter(path => existsSync(resolve(process.cwd(), '..', path)));
  if (!available.length) return;
  if (available.length !== Object.values(reports).length) throw new Error(`Incomplete ${law.toUpperCase()} report set. Regenerate all reports.`);
  return reports;
}

export function caseArchiveSource(law: Law) {
  return liveReportsFor(law)?.caseArchive ?? lawSources[law].caseArchive;
}

export function visualizationSources(law: Law) {
  const files = lawSources[law];
  const live = liveReportsFor(law);
  const corpus = live ? Object.values(live) : [files.archive, files.inventory, files.packages, files.caseArchive];
  const optional = live ? [] : [...Object.values(files.timelines ?? {}), ...(files.audits ?? []).map(item => item.report)];
  return [...new Set([...corpus, files.versions, files.promulgation, ...optional].filter((path): path is string => Boolean(path)))];
}

const auditReports = new Map<string, LawAudit>();

export function supplementaryViews(provision: ProvisionData) {
  if (liveReportsFor(provision.law)) return { timeline: undefined, audit: undefined };
  const files = lawSources[provision.law];
  const timelinePath = files.timelines?.[provision.section];
  const timeline = timelinePath ? readLawFile<CaseStudy>(timelinePath) : undefined;
  const audits = (files.audits ?? []).flatMap(item => {
    const report = auditReports.get(item.report) ?? readLawFile<LawAudit>(item.report);
    auditReports.set(item.report, report);
    return report.law === provision.law && report.snapshot === provision.snapshot && report.sourceSha256 === provision.sourceSha256 &&
      (!provision.revision || report.revision === provision.revision) && report.sections.some(row => row.section === provision.section) ? [{ report,
        reproduction: [item.source && `git fetch --no-tags ${item.source.repository} ${item.source.ref}`, 'cd web',
          `bun run audit:law ${item.config} ${item.report.replace(/^web\//, '')} --check`].filter(Boolean).join('\n'),
      }] : [];
  });
  const matchingTimeline = timeline?.snapshot === provision.snapshot && timeline.sourceSha256 === provision.sourceSha256 &&
    (!provision.revision || timeline.revision === provision.revision);
  return { timeline: matchingTimeline ? timeline : undefined, audit: audits[0] };
}

function loadSource(law: Law): CorpusSource {
  const files = lawSources[law];
  const live = liveReportsFor(law);
  if (live) return { inventory: readLawFile(live.inventory), report: readLawFile(live.packages) };
  if (files.archive) return readLawFile(files.archive);
  if (!files.inventory || !files.packages) throw new Error(`Missing corpus files for ${law}`);
  return { inventory: readLawFile(files.inventory), report: readLawFile(files.packages) };
}

function loadCorpus(law: Law) {
  const { inventory, report, revision } = loadSource(law);
  const snapshot = 'rows' in inventory ? inventory.source.id : inventory.normSet;
  if (snapshot !== report.normSet) throw new Error(`${law} inventory and report use different norm sets`);
  const coverage = new Map(report.paragraphCoverage.map(row => [row.paragraph, row]));
  const models = new Map<string, ProvisionData['models']>();
  for (const bundle of report.packages) {
    for (const section of bundle.sections) {
      const items = models.get(section.paragraph) ?? [];
      items.push({ id: bundle.id, title: bundle.title, leanModule: bundle.leanModule, statements: section.statements,
        relatedSections: bundle.sections.map(candidate => candidate.paragraph).filter(candidate => candidate !== section.paragraph) });
      models.set(section.paragraph, items);
    }
  }

  const rows = new Map<string, ProvisionData>();
  const entries: Entry[] = [];
  function include(section: string, title: string, text: string, documentId: string, book: string, division: string) {
    const evidence = coverage.get(section);
    if (!evidence || rows.has(section)) throw new Error(`Missing or duplicate coverage for § ${section} ${law}`);
    entries.push([section, title, book, division, coverageOf(evidence)]);
    rows.set(section, { law, section, title, text, documentId, book, division, snapshot, revision, sourceSha256: report.sourceSha256, models: models.get(section) ?? [] });
  }
  if ('rows' in inventory) {
    const books = new Map<number, string>();
    const divisions = new Map<number, string>();
    for (const row of inventory.rows) {
      if (row.kind === 'book') books.set(row.book, row.title);
      if (row.kind === 'heading' && row.label.startsWith('Abschnitt ')) divisions.set(row.book, row.title);
      if (row.kind !== 'paragraph' || row.sourceStatus !== 'text') continue;
      include(row.paragraphKey, row.title, row.text, row.xmlId, books.get(row.book) ?? '', divisions.get(row.book) ?? '');
    }
  } else {
    for (const chapter of inventory.chapters) {
      for (const row of chapter.provisions) {
        if (!row.paragraph || !row.text || !['complete', 'partial', 'pending'].includes(row.status)) continue;
        include(row.paragraph, row.title, row.text, row.xmlDocumentId, inventory.books[chapter.book], chapter.title);
      }
    }
  }
  const index: LawIndex = { snapshot, entries };
  return { index, rows };
}

function corpusFor(law: Law) {
  const existing = cached.get(law);
  if (existing) return existing;
  const corpus = loadCorpus(law);
  cached.set(law, corpus);
  return corpus;
}

export function indexFor(law: Law): LawIndex {
  return corpusFor(law).index;
}

export function provisionFor(law: Law, section: string): ProvisionData | undefined {
  return corpusFor(law).rows.get(section);
}

export function statementLocator(statement: Pick<ReportStatement, 'absatz' | 'satz' | 'nummer'>) {
  return [statement.absatz && `Abs. ${statement.absatz}`, statement.satz && `Satz ${statement.satz}`,
    statement.nummer && `Nr. ${statement.nummer}`].filter(Boolean).join(' ');
}
