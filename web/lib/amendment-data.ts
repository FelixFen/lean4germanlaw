import { compareParagraphs, type VersionReport } from './amendment';
import { indexFor, provisionFor, readLawFile, statementLocator, amendmentSources, type ProvisionData } from './index-data';
import type { Law } from './model';

interface PromulgationManifest {
  sources: { id: string; url: string; citation?: string }[];
  sourceHistory?: { primaryEvidence?: { findings: { id: string; paragraphs: string[]; locator: string; inForceFrom: string;
    conclusion: string; references: { sourceId: string; pdfPage: number }[] }[] } };
}

const reports = new Map<Law, VersionReport>();
const promulgations = new Map<string, PromulgationManifest>();

function dayOf(providerBuildDate?: string) {
  return providerBuildDate?.slice(0, 8).replace(/^(\d{4})(\d{2})(\d{2})$/u, '$1-$2-$3');
}


export function amendmentFor(provision: ProvisionData) {
  const { law, section, models } = provision;
  const { versions, promulgation } = amendmentSources(law);
  if (!versions) return;
  const report = reports.get(law) ?? readLawFile<VersionReport>(versions);
  reports.set(law, report);
  const change = report.changes.find(item => item.paragraph === section);
  if (!change) return;
  const affected = new Set(change.affectedStatements);
  const impact = models.flatMap(model => model.statements.filter(statement => affected.has(statement.id)).map(statement => ({
    id: statement.id, locator: statementLocator(statement), subsection: statement.absatz?.toString() ?? null,
    excerpt: statement.excerpt, model: model.title, rules: statement.leanRules, theorems: statement.leanTheorems, cases: statement.caseIds,
  })));
  const related = new Map(models.flatMap(model => model.relatedSections.map(target => [target, model.title] as const)));
  const neighbors = [...related].map(([number, reason]) => ({ number, reason, title: provisionFor(law, number)?.title ?? '' }));

  const key = section.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const reference = new RegExp(String.raw`(?<!§)§(?!§)\s*${key}(?![a-z0-9])\s*(?:(?:Abs\.|Absatz|Satz|Nr\.|Nummer)\s+\d+[a-z]*\s*)*\b${law.toUpperCase()}\b`, 'u');
  const citations = indexFor(law).entries.flatMap(([number, title]) => {
    if (number === section) return [];
    const match = provisionFor(law, number)?.text.match(reference);
    return match ? [{ number, title, quote: match[0] }] : [];
  });
  const since = dayOf(report.older.providerBuildDate);
  const until = dayOf(report.newer.providerBuildDate);
  const manifest = promulgation ? promulgations.get(promulgation) ?? readLawFile<PromulgationManifest>(promulgation) : undefined;
  if (promulgation && manifest) promulgations.set(promulgation, manifest);
  const effective = since && until ? (manifest?.sourceHistory?.primaryEvidence?.findings ?? [])
    .filter(row => row.paragraphs.includes(section) && row.inForceFrom > since && row.inForceFrom <= until)
    .map(row => ({ id: row.id, date: row.inForceFrom, locator: row.locator, conclusion: row.conclusion,
      references: row.references.flatMap(ref => {
        const source = manifest?.sources.find(item => item.id === ref.sourceId);
        return source?.url.startsWith('https://') ? [{ citation: source.citation ?? ref.sourceId, url: `${source.url}#page=${ref.pdfPage}`, page: ref.pdfPage }] : [];
      }),
    })) : [];
  return {
    law, section, change, older: report.older, newer: report.newer, currentModelSnapshot: provision.snapshot,
    edits: compareParagraphs(change.before.paragraphs ?? [], change.after.paragraphs ?? []), impact, neighbors, citations, effective,
  };
}

export type AmendmentData = NonNullable<ReturnType<typeof amendmentFor>>;
