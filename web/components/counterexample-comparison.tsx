'use client';

import { useState } from 'react';
import type { CounterexampleData } from '../lib/counterexample';
import type { FindingStatus } from '../lib/model';

const statusLabels: Record<FindingStatus, string> = { supported: 'Gestützt', refuted: 'Widerlegt', open: 'Offen' };
const statusMarks: Record<FindingStatus, string> = { supported: '✓', refuted: '×', open: '–' };
const evidenceLabels: Record<string, string> = { yes: 'Bejaht', no: 'Verneint', unknown: 'Offen', disputed: 'Streitig' };
const clock = new Intl.DateTimeFormat('de-DE', { dateStyle: 'medium', timeStyle: 'short', timeZone: 'UTC' });

function sameOutcome(item: CounterexampleData['outcomes'][number]) {
  return item.left.status === item.right.status && item.left.eventAt === item.right.eventAt;
}

function Evidence({ evidence }: { evidence: string[] }) {
  return <span className="premise-value">{evidence.length ? evidence.map(key => evidenceLabels[key] ?? key).join(' · ') : 'Nicht erfasst'}</span>;
}

function Outcome({ result }: { result: CounterexampleData['outcomes'][number]['left'] }) {
  return <div className="counter-value">
    <span className={`finding-status ${result.status}`}><span aria-hidden="true">{statusMarks[result.status]}</span>{statusLabels[result.status]}</span>
    {result.eventAt !== null && <time dateTime={new Date(result.eventAt * 1000).toISOString()}>{clock.format(result.eventAt * 1000)}</time>}
  </div>;
}

export default function CounterexampleComparison({ examples, citation, snapshot, initialStatement }: {
  examples: CounterexampleData[]; citation: string; snapshot: string; initialStatement?: string;
}) {
  const [selected, setSelected] = useState(() => Math.max(0, examples.findIndex(item => item.statement.id === initialStatement)));
  const compare = examples[selected];
  const changed = compare.outcomes.filter(item => !sameOutcome(item))
    .sort((a, b) => Number(b.id === compare.mainFinding) - Number(a.id === compare.mainFinding));
  const unchanged = compare.outcomes.filter(sameOutcome);
  const caseLabels = [compare.left, compare.right];

  return (
    <section className="counterexample-section" id="gegenprobe" aria-labelledby="counterexample-title">
      <header className="feature-heading">
        <p>{citation} · Vergleich ausführbarer Lean-Fälle</p>
        <h2 id="counterexample-title">Was ändert das Ergebnis?</h2>
      </header>
      {examples.length > 1 && <div className="counter-options">
        <label htmlFor="counter-statement">Geprüfte Aussage</label>
        <select id="counter-statement" value={selected} onChange={event => setSelected(Number(event.target.value))}>
          {examples.map((item, index) => <option value={index} key={`${item.statement.id}-${index}`}>
            {item.statement.locator ? `${item.statement.locator} · ` : ''}{item.statement.excerpt}
          </option>)}
        </select>
      </div>}
      <div className="counter-quote"><strong>{compare.statement.locator}</strong> <q>{compare.statement.excerpt}</q></div>
      <div className="counter-cases" aria-label="Verglichene Fälle">
        {caseLabels.map((caseData, i) => <article key={caseData.id}>
          <h3>Fall {i === 0 ? 'A' : 'B'}</h3>
          <p>{caseData.description}</p>
        </article>)}
      </div>
      <table className="counter-table premise-table">
        <thead><tr><th scope="col">Unterschiedliche Fallannahmen</th><th scope="col">Fall A</th><th scope="col">Fall B</th></tr></thead>
        <tbody>{compare.changes.map(difference => <tr key={difference.label}>
          <th scope="row">{difference.label}</th>
          <td><Evidence evidence={difference.left} /></td><td><Evidence evidence={difference.right} /></td>
        </tr>)}</tbody>
      </table>
      <table className="counter-table outcome-table">
        <thead><tr><th scope="col">Abweichende Feststellungen</th><th scope="col">Fall A</th><th scope="col">Fall B</th></tr></thead>
        <tbody>{changed.map(result => <tr className={result.id === compare.mainFinding ? 'counter-main-finding' : undefined} key={result.id}>
          <th scope="row">{result.label}</th><td><Outcome result={result.left} /></td><td><Outcome result={result.right} /></td>
        </tr>)}</tbody>
      </table>
      <details className="feature-disclosure" key={compare.mainFinding}>
        <summary>{compare.shared.length} gemeinsame Fallannahmen und {unchanged.length} gleiche {unchanged.length === 1 ? 'Feststellung' : 'Feststellungen'}</summary>
        <ul>{compare.shared.map(item => <li key={item.label}>{item.label} · <Evidence evidence={item.evidence} /></li>)}</ul>
        {unchanged.length > 0 && <ul>{unchanged.map(item => <li key={item.id}>{item.label} <Outcome result={item.left} /></li>)}</ul>}
      </details>
      <details className="feature-disclosure">
        <summary>Lean-Bericht und Prüfstichtag</summary>
        <p>Verglichen werden Fälle derselben Feststellung mit gleichem Prüfstichtag und, sofern ausgewiesen, gleichem Auslegungsprofil. Die Ergebnisse stammen aus dem archivierten Lean-Lauf.</p>
        <ul>
          <li>Normenstand <code>{snapshot}</code></li>
          {compare.left.asOf !== null && <li>Prüfstichtag im Modell {clock.format(compare.left.asOf * 1000)}</li>}
          {caseLabels.map(item => <li key={item.id}>Fall-ID <code>{item.id}</code></li>)}
          {compare.statement.theorems.map(name => <li key={name}><code>{name}</code></li>)}
        </ul>
      </details>
    </section>
  );
}
