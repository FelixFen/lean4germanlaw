import type { AuditCheck, AuditScenario } from './audit-model';

export interface Finding {
  id: string;
  outcome: string;
  subject: string;
  sources: string[];
  status: 'supported' | 'refuted' | 'open';
  eventAt: number | null;
}

export interface ReportCase {
  id: string;
  description: string;
  asOf: number | null;
  findings: Finding[];
}

export interface OutcomeCheck {
  package: string;
  section: string;
  label: string;
  alternatives: string[];
  scenarios: { id: string; label: string; expected: Record<string, Finding['status']> }[];
}

export function auditOutcomes(spec: OutcomeCheck, cases: ReportCase[]) {
  const checks: AuditCheck[] = [];
  const scenarios: AuditScenario[] = [];
  const conflicts: string[] = [];
  let comparable = 0;
  for (const item of cases) {
    const dates = new Map<string, Set<number>>();
    for (const fact of item.findings) {
      if (!spec.alternatives.includes(fact.id) || fact.status !== 'supported' || fact.eventAt === null) continue;
      if (!dates.has(fact.subject)) dates.set(fact.subject, new Set());
      dates.get(fact.subject)?.add(fact.eventAt);
    }
    if (dates.size) comparable++;
    if ([...dates.values()].some(ticks => ticks.size > 1)) conflicts.push(item.id);
  }
  checks.push({ id: `outcomes:${spec.package}`, label: spec.label, section: spec.section,
    status: conflicts.length ? 'fail' : comparable ? 'pass' : 'review',
    detail: conflicts.length ? `Mehrere gestützte Zeitpunkte für denselben Gegenstand in ${conflicts.join(', ')}.` :
      `${comparable} Fälle mit gestütztem Zeitpunkt verglichen. Übereinstimmende Zeitpunkte sind vereinbar.`,
  });

  for (const scenario of spec.scenarios) {
    const item = cases.find(candidate => candidate.id === scenario.id);
    const mismatches = Object.entries(scenario.expected).filter(([id, status]) =>
      item?.findings.find(finding => finding.id === id)?.status !== status);
    checks.push({ id: `case:${scenario.id}`, label: scenario.label, section: spec.section,
      status: mismatches.length || !item ? 'fail' : 'pass',
      detail: mismatches.length ? `Abweichende oder fehlende Feststellung: ${mismatches.map(([id]) => id).join(', ')}.` :
        item?.description ?? 'Fall fehlt im Bericht.',
    });
    if (item) scenarios.push({ section: spec.section, id: item.id, label: scenario.label, description: item.description,
      findings: item.findings.filter(finding => spec.alternatives.includes(finding.id))
        .map(({ id, outcome, status, eventAt }) => ({ id, label: outcome, status, eventAt })),
    });
  }
  return { checks, scenarios };
}
