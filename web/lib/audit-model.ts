export type AuditStatus = 'pass' | 'review' | 'fail';

export interface AuditClaim {
  id: string;
  cite: string;
  excerpt: string;
  status: string;
  rules: string[];
  theorems: string[];
  cases: number;
}

export interface AuditSection {
  section: string;
  title: string;
  documentId: string;
  claims: AuditClaim[];
}

export interface CitationEdge {
  from: string;
  to: string;
  quote: string;
  locator: string;
  basis: 'reviewed' | 'explicit';
}

export interface ImportEdge {
  from: string;
  to: string;
  modules: string[];
}

export interface AuditCheck {
  id: string;
  label: string;
  section?: string;
  status: AuditStatus;
  detail: string;
}

export interface AuditScenario {
  section: string;
  id: string;
  label: string;
  description: string;
  findings: { id: string; label: string; status: 'supported' | 'refuted' | 'open'; eventAt: number | null }[];
}

export interface LawAudit {
  schemaVersion: 1;
  law: string;
  title: string;
  revision: string;
  snapshot: string;
  sourceSha256: string;
  leanVersion: string;
  sections: AuditSection[];
  citations: CitationEdge[];
  imports: ImportEdge[];
  checks: AuditCheck[];
  scenarios: AuditScenario[];
}
