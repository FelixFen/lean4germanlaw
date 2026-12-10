'use client';

import { useState } from 'react';
import type { AuditStatus, CitationEdge, ImportEdge, LawAudit } from '../lib/audit-model';

const checkLabels: Record<AuditStatus, string> = { pass: 'Bestanden', review: 'Zu prüfen', fail: 'Fehler' };
const findingLabels = { supported: 'Gestützt', refuted: 'Widerlegt', open: 'Offen' };
const findingMarks = { supported: '✓', refuted: '×', open: '–' };
const clock = new Intl.DateTimeFormat('de-DE', { dateStyle: 'medium', timeStyle: 'short', timeZone: 'UTC' });
export default function LawAuditView({ audit, initialSection, reproductionCommand, findingNames = {} }: {
  audit: LawAudit; initialSection: string; reproductionCommand: string; findingNames?: Record<string, string>;
}) {
  const [selected, setSelected] = useState(initialSection);
  const [mode, setMode] = useState<'citations' | 'imports'>('citations');
  const [onlyOpen, showOnlyOpen] = useState(false);
  const [selectedScenario, setScenario] = useState<string>();
  const law = audit.law.toUpperCase();
  const headings = new Map(audit.sections.map(section => [section.section, section]));
  const activeSection = headings.get(selected);
  const edges = audit[mode];
  const incoming = edges.filter(edge => edge.to === selected);
  const outgoing = edges.filter(edge => edge.from === selected);
  const scenarios = audit.scenarios.filter(item => item.section === selected);
  const scenario = scenarios.find(item => item.id === selectedScenario) ?? scenarios[0];
  const selectedTimes = [...new Set(scenario?.findings.filter(finding => finding.status === 'supported').flatMap(finding =>
    finding.eventAt === null ? [] : [finding.eventAt]) ?? [])];
  const findingColumns = new Map(scenarios.flatMap(item => item.findings.map(finding => [finding.id, finding.label] as const)));
  const localChecks = audit.checks.filter(check => !check.section || check.section === selected);
  const visibleChecks = localChecks.filter(check => !onlyOpen || check.status !== 'pass');
  const totals = audit.checks.reduce((sum, check) => ({ ...sum, [check.status]: sum[check.status] + 1 }), { pass: 0, review: 0, fail: 0 });

  function neighborList(list: (CitationEdge | ImportEdge)[], direction: 'from' | 'to') {
    const grouped = new Map<string, (CitationEdge | ImportEdge)[]>();
    for (const edge of list) {
      const target = edge[direction];
      grouped.set(target, [...grouped.get(target) ?? [], edge]);
    }
    return grouped.size ? (
      <ul className="graph-neighbors">
        {[...grouped].map(([number, links]) => {
          const title = headings.get(number)?.title;
          return <li key={number}>
            {title ? <button type="button" className="graph-node" onClick={() => setSelected(number)}>
              <strong>§ {number}</strong><span>{title}</span>
            </button> : <a className="graph-node" href={`https://www.gesetze-im-internet.de/${audit.law}/__${encodeURIComponent(number)}.html`}>
              <strong>§ {number} ↗</strong><span>Gesetzestext</span>
            </a>}
            <details className="edge-source">
              <summary>{mode === 'citations' ? `${links.length} ${links.length === 1 ? 'Textstelle' : 'Textstellen'}` : 'Importpfad'} anzeigen</summary>
              <ul>{links.map((link, index) => <li key={index}>{'quote' in link ? <>
                <strong>§ {link.from} {link.locator}</strong><q>{link.quote}</q>
              </> : <ol className="module-path">{link.modules.map(name => <li key={name}><code>{name}</code></li>)}</ol>}</li>)}</ul>
            </details>
          </li>;
        })}
      </ul>
    ) : <p className="graph-empty">Im Prüfbereich nicht belegt.</p>;
  }

  return <section className="law-audit" id="pruefung" aria-labelledby="audit-title">
    <header className="audit-header">
      <div>
        <p className="audit-context">{audit.title}</p>
        <h2 id="audit-title">Verweise &amp; Prüfungen</h2>
      </div>
      <div className="audit-totals" aria-label="Prüfstatus im gesamten Bereich">
        {(['pass', 'review', 'fail'] as const).map(status => <span key={status} className={status}>
          <strong>{totals[status]}</strong> {checkLabels[status]}
        </span>)}
      </div>
    </header>
    <div className="audit-selector" role="group" aria-label="Paragraph im Prüfbereich auswählen">
      {audit.sections.map(section => <button key={section.section} type="button" aria-pressed={section.section === selected}
        onClick={() => setSelected(section.section)}>§ {section.section}</button>)}
    </div>
    <div className="graph-panel">
      <div className="graph-heading">
        <h3>Abhängigkeiten</h3>
        <div className="graph-mode" role="group" aria-label="Art der Abhängigkeit">
          <button type="button" aria-pressed={mode === 'citations'} onClick={() => setMode('citations')}>Gesetzesverweise</button>
          <button type="button" aria-pressed={mode === 'imports'} onClick={() => setMode('imports')}>Lean-Importe</button>
        </div>
      </div>
      <div className="dependency-flow" aria-label={`Abhängigkeiten von § ${selected} ${law}`}>
        <div className="graph-side incoming"><h4>{mode === 'citations' ? 'Verweisen hierher' : 'Importieren dieses Modell'}</h4>{neighborList(incoming, 'from')}</div>
        <div className="graph-focus"><h4>Ausgewählter Paragraph</h4>
          <div className="graph-node focus-node" role="status" data-incoming={incoming.length > 0} data-outgoing={outgoing.length > 0}><strong>§ {selected} {law}</strong><span>{activeSection?.title}</span></div>
        </div>
        <div className="graph-side outgoing"><h4>{mode === 'citations' ? 'Verweist auf' : 'Importierte Modelle'}</h4>{neighborList(outgoing, 'to')}</div>
      </div>
      <p className="graph-note">{mode === 'citations' ? 'Gesicherte Textverweise im gewählten Normenstand.' : 'Importpfade zwischen Modell- und Fallmodulen aus der geprüften Revision.'}</p>
    </div>

    <details className="audit-claims" key={selected}>
      <summary>§ {selected} {law} · {activeSection?.claims.length ?? 0} Aussagen im Bericht</summary>
      <ul>{activeSection?.claims.map(claim => <li key={claim.id}>
        <strong>{claim.cite || 'Aussage'}</strong> <q>{claim.excerpt}</q>
        <small>{claim.status === 'modeled' ? 'Modelliert' : claim.status === 'premise' ? 'Prämisse' : 'Offen'} · {claim.cases} Fallbezüge</small>
        {[...claim.rules, ...claim.theorems].map(name => <code key={name}>{name}</code>)}
      </li>)}</ul>
    </details>

    <div className="audit-checks">
      <div className="audit-subheading">
        <h3>Prüfprotokoll · § {selected}</h3>
        <label><input type="checkbox" checked={onlyOpen} onChange={event => showOnlyOpen(event.target.checked)} /> Offene Punkte und Fehler</label>
      </div>
      <ul className="check-list" aria-label="Prüfungen zum ausgewählten Paragraphen">
        {visibleChecks.map(check => <li key={check.id}>
          <span className={`check-status ${check.status}`}>{checkLabels[check.status]}</span>
          <div><strong>{check.label}</strong><p>{check.detail}</p></div>
        </li>)}
      </ul>
      {!visibleChecks.length && <p className="graph-empty">Keine offenen Punkte oder Fehler in dieser Auswahl.</p>}
    </div>

    {scenarios.length > 0 && <div className="audit-scenarios">
      <h3>Grenzfälle im Modell</h3>
      <p className="graph-note">Fall auswählen, um den entscheidenden Sachverhalt zu lesen.</p>
      <div className="matrix-scroll" role="region" tabIndex={0} aria-label="Prüfmatrix der Grenzfälle">
        <table className="matrix audit-matrix">
          <thead><tr><th scope="col">Prüffall</th>{[...findingColumns].map(([id, label]) =>
            <th key={id} scope="col">{findingNames[id] ?? label}</th>)}</tr></thead>
          <tbody>{scenarios.map(item => <tr key={item.id} className={item.id === scenario?.id ? 'active-scenario' : undefined}>
            <th scope="row"><button type="button" aria-pressed={item.id === scenario?.id} onClick={() => setScenario(item.id)}>{item.label}</button></th>
            {[...findingColumns.keys()].map(id => {
              const finding = item.findings.find(candidate => candidate.id === id);
              return <td key={id}>{finding ? <span className={`finding-status ${finding.status}`}>
                <span aria-hidden="true">{findingMarks[finding.status]}</span>{findingLabels[finding.status]}</span> : '–'}</td>;
            })}
          </tr>)}</tbody>
        </table>
      </div>
      {scenario && <div className="scenario-detail" role="status"><strong>{scenario.label}</strong><span>{scenario.description}</span>
        {selectedTimes.map(seconds => <time key={seconds} dateTime={new Date(seconds * 1000).toISOString()}>
          Zeitpunkt im Modell · {clock.format(seconds * 1000)}
        </time>)}
      </div>}
    </div>}

    <details className="audit-reproduce">
      <summary>Prüfung reproduzieren</summary>
      <p>Der Lauf baut das gepinnte Lean-Projekt und führt die archivierten Fälle erneut aus.</p>
      <dl>
        <dt>Git-Revision</dt><dd><code>{audit.revision}</code></dd>
        <dt>Normenstand</dt><dd><code>{audit.snapshot}</code></dd>
        <dt>Lean</dt><dd><code>{audit.leanVersion}</code></dd>
      </dl>
      <pre><code>{reproductionCommand}</code></pre>
    </details>
  </section>;
}
