import { amendmentFor, type AmendmentData } from './amendment-data';
import type { LawAudit } from './audit-model';
import type { CounterexampleData } from './counterexample';
import { counterexamplesFor } from './counterexample-data';
import { provisionFor, supplementaryViews, type ProvisionData } from './index-data';
import { sourceUrl, type CaseStudy, type Law } from './model';

export type VisualPanel =
  | { kind: 'amendment-impact'; anchor: 'fassungsvergleich'; label: string; data: AmendmentData }
  | { kind: 'counterexample'; anchor: 'gegenprobe'; label: string; data: CounterexampleData[] }
  | { kind: 'case-timeline'; anchor: 'fallvergleich'; label: string; data: CaseStudy }
  | { kind: 'audit'; anchor: 'pruefung'; label: string; data: { report: LawAudit; reproduction: string } };

export interface VisualContent {
  schemaVersion: 1;
  provision: Omit<ProvisionData, 'text'>;
  citation: string;
  officialUrl: string;
  paragraphs: string[];
  panels: VisualPanel[];
}

export function compileVisualContent(law: Law, section: string): VisualContent | undefined {
  const item = provisionFor(law, section);
  if (!item) return;

  const { text, ...provision } = item;
  const paragraphs = text.split(/\n+|(?<=\.)\s*(?=\(\d+[a-z]*\)\s+[A-ZÄÖÜ])/u).filter(part => part.trim());
  const { timeline, audit } = supplementaryViews(item);
  const amendment = amendmentFor(item);
  const examples = counterexamplesFor(item);
  const panels: VisualPanel[] = [];
  if (amendment) panels.push({ kind: 'amendment-impact', anchor: 'fassungsvergleich', label: 'Fassungen', data: amendment });
  if (examples.length) panels.push({ kind: 'counterexample', anchor: 'gegenprobe', label: 'Gegenprobe', data: examples });
  if (timeline) panels.push({ kind: 'case-timeline', anchor: 'fallvergleich', label: 'Fallvergleich', data: timeline });
  if (audit) panels.push({ kind: 'audit', anchor: 'pruefung', label: 'Prüfungen', data: audit });
  return { schemaVersion: 1, provision, citation: `§ ${section} ${law.toUpperCase()}`,
    officialUrl: sourceUrl(law, section), paragraphs, panels };
}
