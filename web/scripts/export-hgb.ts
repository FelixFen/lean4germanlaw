import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { gunzipSync, gzipSync } from 'node:zlib';
import { evidenceCase, type EvidenceCase } from '../lib/counterexample';
import type { CaseStudy, Evidence, Finding, Statement } from '../lib/model';

interface Inventory {
  normSet: string;
  books: Record<string, string>;
  provisionsWithText: number;
  chapters: { book: string; title: string; provisions: { paragraph: string; title: string; text: string; xmlDocumentId: string; status: string }[] }[];
}

type ReportFinding = Omit<Finding, 'evidence'> & { witness: Evidence[]; refutedBy: Evidence[]; gaps: Evidence[] };
interface FullReport {
  normSet: string;
  sourceSha256: string;
  packages: {
    id: string;
    leanModule: string;
    limits: string[];
    sections: { paragraph: string; statements: Statement[] }[];
    cases: (Omit<EvidenceCase, 'asOf' | 'findings'> & { asOf: number; findings: (EvidenceCase['findings'][number] & ReportFinding)[] })[];
  }[];
}

const input = process.argv[2];
if (!input) throw new Error('Usage: bun run export:hgb <git-revision-with-HGB-reports>');

function git(args: string[]) {
  return execFileSync('git', args, { maxBuffer: 8 * 1024 * 1024 });
}

const revision = git(['rev-parse', '--verify', '--end-of-options', `${input}^{commit}`]).toString().trim();
const inventory: Inventory = JSON.parse(git(['show', `${revision}:reports/hgb-inventar.json`]).toString());
const archive = git(['show', `${revision}:reports/hgb-pakete-faelle.json.gz`]);
const report: FullReport = JSON.parse(gunzipSync(archive).toString());
if (inventory.normSet !== report.normSet) throw new Error('HGB inventory and report use different norm sets');

const summary = JSON.parse(git(['show', `${revision}:reports/hgb-pakete.json`]).toString());
if (summary.normSet !== report.normSet || summary.sourceSha256 !== report.sourceSha256) {
  throw new Error('HGB case archive and summary use different sources');
}

const provision = inventory.chapters.flatMap(chapter => chapter.provisions).find(row => row.paragraph === '10');
const bundle = report.packages.find(candidate => candidate.id === 'commercial-register-publication');
const section = bundle?.sections.find(item => item.paragraph === '10');
if (!provision || !bundle || !section) throw new Error('Missing § 10 HGB case evidence');

function premiseTime(premises: Evidence[], label: string) {
  const clues = premises.filter(item => item.evidence === 'yes' && item.label.startsWith(label));
  if (!clues.length) return null;
  const moments = new Set(clues.map(clue => {
    const match = clue.label.match(/(\d{4}-\d{2}-\d{2}) \(Tagessekunde (\d+)\)$/);
    if (!match) throw new Error(`Missing timestamp: ${clue.label}`);
    return Date.parse(`${match[1]}T00:00:00Z`) / 1000 + Number(match[2]);
  }));
  if (moments.size !== 1) throw new Error(`Ambiguous timestamp: ${label}`);
  return [...moments][0];
}

const examples = ['entry-day-end', 'earlier-retrieval', 'later-first-retrieval', 'later-retrieval-only'];
const cases = examples.map(key => {
  const item = bundle.cases.find(candidate => candidate.id === `hgb-publication-${key}`);
  if (!item) throw new Error(`Missing case ${key}`);
  const registrationAt = premiseTime(item.premises, 'Zeitpunkt der nachgewiesenen Wiedergabefähigkeit');
  if (registrationAt === null) throw new Error(`Missing registration evidence for ${key}`);
  return {
    id: item.id,
    description: item.description,
    asOf: item.asOf,
    registrationAt,
    availabilityAt: premiseTime(item.premises, 'Belegter Zeitpunkt der Abrufmöglichkeit'),
    findings: item.findings.map(({ id, outcome, status, eventAt, sources, witness, refutedBy, gaps }) => ({
      id, outcome, status, eventAt, sources,
      evidence: (status === 'supported' ? witness : status === 'refuted' ? refutedBy : gaps)
        .map(({ label, evidence, basis }) => ({ label, evidence, basis })),
    })),
  };
});
const dayEnd = cases[0].findings.find(finding => finding.id === 'day-end-publication' && finding.status === 'supported')?.eventAt;
if (dayEnd == null || cases.some(item => item.registrationAt !== cases[0].registrationAt)) {
  throw new Error('The cases need a shared register day and an established cutoff');
}

const study: CaseStudy = {
  revision, snapshot: report.normSet, sourceSha256: report.sourceSha256,
  title: provision.title, xmlDocumentId: provision.xmlDocumentId, text: provision.text,
  leanModule: bundle.leanModule, limits: bundle.limits, dayEnd, cases,
  statements: section.statements.map(({ id, absatz, satz, nummer, excerpt, leanTheorems, premises }) => ({
    id, absatz, satz, nummer, excerpt, leanTheorems, premises,
  })),
};

const corpus = gzipSync(JSON.stringify({ inventory, report: summary, revision }));
writeFileSync(new URL('../data/hgb-corpus.json.gz', import.meta.url), corpus);
const comparison = gzipSync(JSON.stringify({ normSet: report.normSet, sourceSha256: report.sourceSha256,
  packages: report.packages.map(item => ({ id: item.id, cases: item.cases.map(evidenceCase) })),
}));
writeFileSync(new URL('../data/hgb-case-evidence.json.gz', import.meta.url), comparison);
writeFileSync(new URL('../data/hgb-10.json', import.meta.url), `${JSON.stringify(study, null, 2)}\n`);
