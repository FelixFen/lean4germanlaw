import lawRegistry from '../data/laws.json';

export type Law = keyof typeof lawRegistry;
export const laws = Object.keys(lawRegistry) as Law[];

export function isLaw(value: string): value is Law {
  return Object.hasOwn(lawRegistry, value);
}

export function provisionUrl(law: Law, section: string) {
  return `/${law}/${encodeURIComponent(section)}`;
}

export type Coverage = 'modeled' | 'linked' | 'unlinked';
export type Entry = [section: string, title: string, book: string, division: string, coverage: Coverage];

export interface LawIndex {
  snapshot: string;
  entries: Entry[];
}

export type FindingStatus = 'supported' | 'refuted' | 'open';
export interface Evidence {
  label: string;
  evidence: string;
  basis: string;
}

export interface Finding {
  id: string;
  outcome: string;
  status: FindingStatus;
  eventAt: number | null;
  sources: string[];
  evidence: Evidence[];
}

export interface ModelCase {
  id: string;
  description: string;
  asOf: number;
  registrationAt: number;
  availabilityAt: number | null;
  findings: Finding[];
}

export interface Statement {
  id: string;
  absatz: string;
  satz: number;
  nummer: string | null;
  excerpt: string;
  leanTheorems: string[];
  premises: string[];
}

export interface CaseStudy {
  revision: string;
  snapshot: string;
  xmlDocumentId: string;
  title: string;
  text: string;
  sourceSha256: string;
  leanModule: string;
  limits: string[];
  dayEnd: number;
  cases: ModelCase[];
  statements: Statement[];
}

export interface CoverageRow {
  paragraph: string;
  linkedRules: boolean;
  allInventoriedPackageStatementsModeled: boolean;
}

export function coverageOf(row: CoverageRow): Coverage {
  if (row.allInventoriedPackageStatementsModeled) return 'modeled';
  return row.linkedRules ? 'linked' : 'unlinked';
}

export function sourceUrl(law: Law, section: string) {
  return `https://www.gesetze-im-internet.de/${law}/__${encodeURIComponent(section)}.html`;
}
