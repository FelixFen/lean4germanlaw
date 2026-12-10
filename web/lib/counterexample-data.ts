import { evidenceCase, findCounterexamples, type EvidenceCase, type CounterexampleData } from './counterexample';
import { caseArchiveSource, readLawFile, statementLocator, type ProvisionData } from './index-data';
import type { Law } from './model';

interface CaseArchive {
  normSet: string;
  sourceSha256: string;
  packages: { id: string; cases: EvidenceCase[] }[];
}

const cache = new Map<Law, { normSet: string; sourceSha256: string; byId: Map<string, EvidenceCase[]> }>();

function loadCases(law: Law, path: string) {
  const previous = cache.get(law);
  if (previous) return previous;
  const { normSet, sourceSha256, packages } = readLawFile<CaseArchive>(path);
  const result = { normSet, sourceSha256, byId: new Map(packages.map(item => [item.id, item.cases.map(evidenceCase)])) };
  cache.set(law, result);
  return result;
}

export function counterexamplesFor(provision: ProvisionData): CounterexampleData[] {
  const path = caseArchiveSource(provision.law);
  if (!path || !provision.models.some(model => model.statements.some(statement => statement.caseIds.length > 1))) return [];
  const archive = loadCases(provision.law, path);
  if (archive.normSet !== provision.snapshot || archive.sourceSha256 !== provision.sourceSha256) {
    throw new Error(`Case archive and source snapshot differ for ${provision.law}`);
  }
  return provision.models.flatMap(model => findCounterexamples(model.statements.map(statement => ({ id: statement.id,
    locator: statementLocator(statement), excerpt: statement.excerpt, cases: statement.caseIds, theorems: statement.leanTheorems,
  })), archive.byId.get(model.id) ?? []));
}
