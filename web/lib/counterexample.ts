import type { FindingStatus } from './model';

export interface EvidenceCase {
  id: string;
  description: string;
  asOf: number | null;
  profile?: string;
  premises: { label: string; basis: string; evidence: string }[];
  findings: { id: string; subject: string; outcome: string; status: FindingStatus; eventAt: number | null; sources: string[] }[];
}

export interface ComparedStatement {
  id: string;
  locator: string;
  excerpt: string;
  cases: string[];
  theorems: string[];
}

interface CaseSummary {
  id: string;
  description: string;
  asOf: number | null;
}

interface Difference {
  label: string;
  left: string[];
  right: string[];
}

interface FindingComparison {
  id: string;
  label: string;
  left: { status: FindingStatus; eventAt: number | null };
  right: { status: FindingStatus; eventAt: number | null };
}

export interface CounterexampleData {
  statement: ComparedStatement;
  outcomes: FindingComparison[];
  mainFinding: string;
  left: CaseSummary;
  right: CaseSummary;
  changes: Difference[];
  shared: { label: string; evidence: string[] }[];
}

// Both the exporter and the app use this lossless projection for the fields needed in the comparison.
export function evidenceCase(item: EvidenceCase): EvidenceCase {
  const { id, description, asOf, profile } = item;
  return { id, description, asOf, profile,
    premises: item.premises.filter(premise => premise.basis === 'casePremise')
      .map(({ label, basis, evidence }) => ({ label, basis, evidence })),
    findings: item.findings.map(({ id, subject, outcome, status, eventAt, sources }) =>
      ({ id, subject, outcome, status, eventAt, sources })),
  };
}

function caseEvidence(caseData: EvidenceCase) {
  const facts = new Map<string, Set<string>>();
  for (const premise of caseData.premises) {
    if (premise.basis !== 'casePremise') continue;
    const label = premise.label.replace(/\s+/gu, ' ').trim();
    const states = facts.get(label) ?? new Set<string>();
    states.add(premise.evidence);
    facts.set(label, states);
  }
  return facts;
}

function compareEvidence(left: ReturnType<typeof caseEvidence>, right: ReturnType<typeof caseEvidence>) {
  const changes: Difference[] = [];
  const shared: CounterexampleData['shared'] = [];
  let unpaired = 0;
  for (const label of new Set([...left.keys(), ...right.keys()])) {
    const a = [...left.get(label) ?? []].sort();
    const b = [...right.get(label) ?? []].sort();
    if (a.length === b.length && a.every((value, i) => value === b[i])) shared.push({ label, evidence: a });
    else {
      changes.push({ label, left: a, right: b });
      if (!a.length || !b.length) unpaired++;
    }
  }
  return { changes, shared, unpaired };
}

function findingKey(finding: EvidenceCase['findings'][number]) {
  return JSON.stringify([finding.id, finding.subject, finding.outcome]);
}

function findingChanged(left: FindingComparison['left'], right: FindingComparison['right']) {
  return left.status !== right.status || left.eventAt !== right.eventAt;
}

function compareFindings(left: EvidenceCase, right: EvidenceCase): FindingComparison[] {
  const matches = new Map(right.findings.map(finding => [findingKey(finding), finding]));
  return left.findings.flatMap(item => {
    const target = matches.get(findingKey(item));
    return target ? [{ id: findingKey(item), label: item.outcome,
      left: { status: item.status, eventAt: item.eventAt }, right: { status: target.status, eventAt: target.eventAt },
    }] : [];
  });
}

function rank(left: number[], right: number[]) {
  for (let i = 0; i < left.length; i++) {
    if (left[i] !== right[i]) return left[i] - right[i];
  }
  return 0;
}

export function findCounterexamples(statements: ComparedStatement[], cases: EvidenceCase[]): CounterexampleData[] {
  const facts = new Map(cases.map(item => [item.id, caseEvidence(item)]));
  const best: { score: number[]; item: CounterexampleData }[] = [];
  for (const statement of statements) {
    const ids = new Set(statement.cases);
    const groups = new Map<string, { item: EvidenceCase; finding: EvidenceCase['findings'][number] }[]>();
    for (const item of cases) {
      if (!ids.has(item.id)) continue;
      for (const finding of item.findings) {
        if (!finding.sources.includes(statement.id)) continue;
        const key = JSON.stringify([item.asOf, item.profile, findingKey(finding)]);
        const group = groups.get(key) ?? [];
        group.push({ item, finding });
        groups.set(key, group);
      }
    }
    let candidate: typeof best[number] | undefined;
    for (const group of groups.values()) {
      for (const [i, a] of group.entries()) {
        for (const b of group.slice(i + 1)) {
          if (a.item.id === b.item.id || !findingChanged(a.finding, b.finding)) continue;
          const severity = { supported: 0, refuted: 1, open: 2 };
          const [left, right] = severity[a.finding.status] <= severity[b.finding.status] ? [a, b] : [b, a];
          const { changes, shared, unpaired } = compareEvidence(facts.get(left.item.id)!, facts.get(right.item.id)!);
          if (!changes.length || !shared.length) continue;
          const outcomes = compareFindings(left.item, right.item);
          const flipped = outcomes.filter(row => findingChanged(row.left, row.right)).length;
          const strong = new Set([a.finding.status, b.finding.status]);
          const score = [unpaired, strong.has('supported') && strong.has('refuted') ? 0 : 1,
            -flipped, changes.length, statement.locator.includes('Nr.') ? 0 : 1];
          if (candidate && rank(score, candidate.score) >= 0) continue;
          const summarize = ({ id, description, asOf }: EvidenceCase): CaseSummary => ({ id, description, asOf });
          candidate = { score, item: { statement, mainFinding: findingKey(left.finding), outcomes,
            left: summarize(left.item), right: summarize(right.item), changes, shared } };
        }
      }
    }
    if (candidate) best.push(candidate);
  }
  return best.sort((a, b) => rank(a.score, b.score)).map(candidate => candidate.item);
}
