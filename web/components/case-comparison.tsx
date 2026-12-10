'use client';

import { useState } from 'react';
import { sourceUrl, type CaseStudy, type Finding, type FindingStatus, type Statement } from '../lib/model';

const caseNames: Record<string, string> = {
  'hgb-publication-entry-day-end': 'Tagesablauf',
  'hgb-publication-earlier-retrieval': 'Früherer Abruf',
  'hgb-publication-later-first-retrieval': 'Späterer Erstabruf',
  'hgb-publication-later-retrieval-only': 'Späterer Abruf',
};

const findingNames: Record<string, string> = {
  'actual-first-availability': 'Erstmalige Abrufbarkeit belegt',
  'day-end-publication': 'Vermutung zum Tagesablauf',
  'earlier-publication': 'Frühere Abrufbarkeit belegt',
  'later-publication': 'Spätere Erstabrufbarkeit belegt',
};

const statuses: Record<FindingStatus, string> = { supported: 'Gestützt', refuted: 'Widerlegt', open: 'Offen' };
const symbols: Record<FindingStatus, string> = { supported: '✓', refuted: '×', open: '–' };
const date = new Intl.DateTimeFormat('de-DE', { day: '2-digit', month: '2-digit', year: 'numeric', timeZone: 'UTC' });
const time = new Intl.DateTimeFormat('de-DE', { hour: '2-digit', minute: '2-digit', timeZone: 'UTC' });

function timeParts(seconds: number) {
  const instant = new Date(seconds * 1000);
  return { day: date.format(instant), clock: time.format(instant), iso: instant.toISOString() };
}

function locator(statement: Statement) {
  const { absatz, satz, nummer } = statement;
  return `Abs. ${absatz} Satz ${satz}${nummer ? ` Nr. ${nummer}` : ''}`;
}

function Status({ status }: { status: FindingStatus }) {
  return <span className={`finding-status ${status}`}><span aria-hidden="true">{symbols[status]}</span>{statuses[status]}</span>;
}

function Explanation({ finding, statements }: { finding: Finding; statements: Statement[] }) {
  const references = statements.filter(statement => finding.sources.includes(statement.id));
  return (
    <details className="finding">
      <summary><span>{findingNames[finding.id] ?? finding.outcome}</span><Status status={finding.status} /></summary>
      <div className="finding-body">
        <p>{finding.outcome}.</p>
        {references.map(statement => <p key={statement.id} className="rule-excerpt"><strong>{locator(statement)}</strong> „{statement.excerpt}“</p>)}
        {finding.evidence.length > 0 && <ul className="evidence-list">
          {finding.evidence.map(({ label, basis, evidence }, i) => <li key={`${i}-${label}`}>
            <span>{label}</span>
            <small>{basis === 'casePremise' ? 'Fallannahme' : basis === 'comparison' ? 'Modellprüfung' : basis}
              {evidence === 'no' ? ' · verneint' : evidence === 'unknown' ? ' · offen' : ''}</small>
          </li>)}
        </ul>}
        {references.map(statement => <div key={statement.id} className="theorem">
          {statement.leanTheorems.map(name => <code key={name}>{name}</code>)}
        </div>)}
      </div>
    </details>
  );
}

export default function CaseComparison({ study }: { study: CaseStudy }) {
  const [selected, setSelected] = useState(study.cases[0].id);
  const example = study.cases.find(item => item.id === selected) ?? study.cases[0];
  const result = example.findings.find(finding => finding.id !== 'actual-first-availability' && finding.status === 'supported');
  const events = [
    { label: 'Wirksame Eintragung', at: example.registrationAt, type: 'registration' },
    { label: 'Ablauf des Registertags', at: study.dayEnd, type: 'cutoff' },
  ];
  if (example.availabilityAt !== null) events.push({ label: 'Abrufbarkeit belegt', at: example.availabilityAt, type: 'availability' });
  events.sort((a, b) => a.at - b.at);
  const paragraphs = study.text.split(/(?=\([1-4]\) )/).filter(Boolean);

  return (
    <>
      <div className="provision-header">
        <div className="provision-path"><span>HGB</span><span aria-hidden="true">/</span><span>Handelsregister</span></div>
        <h1>§ 10 HGB</h1>
        <p className="provision-title">{study.title}</p>
      </div>
      <details className="statute-text">
        <summary>Gesetzestext zu § 10</summary>
        <div className="statute-body">
          {paragraphs.map(text => <p key={text.slice(0, 3)}>{text.replace(/\s*([12])\.(?=[a-zäöü])/g, ' $1. ')}</p>)}
          <a className="text-link" href={sourceUrl('hgb', '10')}>Gesetze im Internet <span aria-hidden="true">↗</span></a>
        </div>
      </details>
      <section className="case-section" aria-labelledby="case-title">
        <div className="section-heading">
          <h2 id="case-title">Wann gilt die Eintragung als bekannt gemacht?</h2>
          <span className="context-cite">§ 10 Abs. 4 HGB</span>
        </div>
        <div className="case-control" role="group" aria-label="Ausführbaren Lean-Fall auswählen">
          {study.cases.map(item => <button key={item.id} type="button" aria-pressed={example.id === item.id}
            onClick={() => setSelected(item.id)}>{caseNames[item.id]}</button>)}
        </div>
        <div className="case-panel" key={example.id}>
          <p className="case-description">{example.description}</p>
          <ol className="timeline" aria-label="Zeitachse des ausgewählten Falls">
            {events.map(event => {
              const moment = timeParts(event.at);
              return <li key={event.type} className={`${event.type}${result?.eventAt === event.at ? ' finding-event' : ''}`}>
                <time dateTime={moment.iso}>{moment.day} <span>{moment.clock}</span></time>
                <span className="timeline-node" aria-hidden="true" />
                <span className="event-label">{event.label}</span>
              </li>;
            })}
          </ol>
          <div className="case-result" role="status">
            <span className="result-label">Ergebnis im Modell</span>
            <strong>{result ? `${result.outcome}.` : 'Für den Bekanntmachungszeitpunkt bleibt die Prüfung offen.'}</strong>
            <span className="result-time">Modellzeit · Prüfstichtag {timeParts(example.asOf).day}</span>
          </div>
        </div>
        <div className="findings">
          <h3>Begründung im ausgewählten Fall</h3>
          {example.findings.map(finding => <Explanation key={`${example.id}-${finding.id}`} finding={finding} statements={study.statements} />)}
        </div>
      </section>
      <section className="comparison" aria-labelledby="comparison-title">
        <h2 id="comparison-title">Alle vier Fälle im Vergleich</h2>
        <div className="matrix-scroll" tabIndex={0} role="region" aria-label="Vergleichstabelle der vier Fälle">
          <table className="matrix">
            <thead><tr><th scope="col">Feststellung</th>{study.cases.map(item => <th key={item.id} scope="col"
              className={item.id === example.id ? 'current-case' : undefined}>{caseNames[item.id]}</th>)}</tr></thead>
            <tbody>{study.cases[0].findings.map(row => <tr key={row.id}>
              <th scope="row">{findingNames[row.id] ?? row.outcome}</th>
              {study.cases.map(item => {
                const finding = item.findings.find(target => target.id === row.id);
                return <td key={item.id} className={item.id === example.id ? 'current-case' : undefined}>
                  {finding ? <Status status={finding.status} /> : '–'}
                </td>;
              })}
            </tr>)}</tbody>
          </table>
        </div>
        <details className="model-limits">
          <summary>Geltungsbereich der Modellierung</summary>
          <ul>{study.limits.map(limit => <li key={limit}>{limit}</li>)}</ul>
        </details>
      </section>
    </>
  );
}
