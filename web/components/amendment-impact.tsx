'use client';

import { useState } from 'react';
import type { AmendmentData } from '../lib/amendment-data';
import type { ParagraphChange, VersionMeta } from '../lib/amendment';
import { provisionUrl } from '../lib/model';

const changeLabels = { added: 'Neu', removed: 'Entfallen', renumbered: 'Umnummeriert', revised: 'Geändert', unchanged: 'Gleich geblieben' };
const metadataLabels: Record<string, string> = { heading: 'Überschrift', notes: 'Anmerkungen', presence: 'Vorhandensein' };

function location(number?: string | null) {
  return number ? `Abs. ${number}` : 'Normtext';
}

function editLabel(edit: ParagraphChange) {
  if (edit.kind === 'renumbered') return `${location(edit.before?.number)} → ${location(edit.after?.number)}`;
  return location((edit.after ?? edit.before)?.number);
}

function archiveDate(meta: VersionMeta) {
  const match = meta.providerBuildDate?.match(/^(\d{4})(\d{2})(\d{2})/);
  return match ? `${match[3]}.${match[2]}.${match[1]}` : meta.id;
}

export default function AmendmentImpact({ data, comparisonStatements = [] }: { data: AmendmentData; comparisonStatements?: string[] }) {
  const { edits, change, older, newer, impact, law, section, neighbors, citations, effective } = data;
  const changed = edits.filter(edit => edit.kind !== 'unchanged');
  const [selected, setSelected] = useState(0);
  const active = changed[selected];
  const local = active ? active.after ? impact.filter(item => item.subsection === active.after?.number) : [] : impact;
  const attachedCases = new Set(local.flatMap(item => item.cases));
  const metadata = change.changedParts.filter(part => part !== 'paragraphs');
  const linkedVersion = data.currentModelSnapshot === newer.id;
  const linkedComparisons = linkedVersion ? local.filter(item => comparisonStatements.includes(item.id)) : [];

  return (
    <section className="impact-section" id="fassungsvergleich" aria-labelledby="impact-title">
      <header className="feature-heading">
        <p>§ {section} {law.toUpperCase()} · {archiveDate(older)} → {archiveDate(newer)}</p>
        <h2 id="impact-title">Was ändert die Fassung?</h2>
      </header>
      {changed.length > 0 && <div className="edition-flow">
        <div className="edition-steps" role="group" aria-label="Textänderung auswählen">
          {changed.map((edit, index) => <button type="button" className={`edition-step ${edit.kind}`} key={index}
            aria-pressed={selected === index} onClick={() => setSelected(index)}>
            <span>{changeLabels[edit.kind]}</span><strong>{editLabel(edit)}</strong>
          </button>)}
        </div>
        <div className="edition-text" aria-live="polite">
          <article><h3>Älterer Archivstand <span>{archiveDate(older)}</span></h3>
            <p className={active.before ? '' : 'edition-empty'}>{active.before?.text ?? 'Dieser Absatz fehlt im älteren Archivstand.'}</p>
          </article>
          <article className={active.kind === 'added' ? 'edition-added' : ''}><h3>Jüngerer Archivstand <span>{archiveDate(newer)}</span></h3>
            <p className={active.after ? '' : 'edition-empty'}>{active.after?.text ?? 'Dieser Absatz fehlt im jüngeren Archivstand.'}</p>
          </article>
        </div>
      </div>}
      {effective.length > 0 && <div className="amendment-effective">
        {effective.map(item => <details className="feature-disclosure" key={item.id}>
          <summary>In Kraft seit <time dateTime={item.date}>{item.date.split('-').reverse().join('.')}</time></summary>
          <p>{item.conclusion} <span>{item.locator}.</span></p>
          <ul>{item.references.map(ref => <li key={ref.url}><a href={ref.url}>{ref.citation} · PDF-Seite {ref.page}</a></li>)}</ul>
        </details>)}
      </div>}
      {metadata.length > 0 && <details className="feature-disclosure">
        <summary>Weitere Änderungen · {metadata.map(part => metadataLabels[part] ?? part).join(', ')}</summary>
        <div className="edition-text">
          <article><h3>Älterer Archivstand</h3><p>{change.before.heading}</p><p>{(change.before.notes ?? []).filter(Boolean).join(' · ')}</p></article>
          <article><h3>Jüngerer Archivstand</h3><p>{change.after.heading}</p><p>{(change.after.notes ?? []).filter(Boolean).join(' · ')}</p></article>
        </div>
      </details>}
      <div className="impact-map" aria-label="Prüfpfade der ausgewählten Änderung">
        <div className="impact-origin"><small>Prüfpfade</small><strong>{active ? editLabel(active) : `§ ${section}`}</strong></div>
        <div className="impact-branches">
          <div className="impact-branch"><h3>Lean-Modell</h3>
            {linkedVersion && local.length > 0 ? <ul>{local.map(item => <li key={item.id}>
              <strong>{item.locator}</strong> <q>{item.excerpt}</q>
              <details><summary>{item.rules.length} Regeln und {item.theorems.length} Nachweise</summary>
                {[...item.rules, ...item.theorems].map(name => <code key={name}>{name}</code>)}
              </details>
            </li>)}</ul> : <p>{linkedVersion ? 'Für diese Stelle ist keine Aussage im Vergleichsbericht verknüpft.' : 'Das Lean-Modell gehört zu einem anderen Normenstand.'}</p>}
          </div>
          <div className="impact-branch"><h3>Fallprüfungen</h3>
            <div>
              {linkedVersion ? attachedCases.size > 0 ? <details><summary>{attachedCases.size} Fallbezüge an dieser Stelle</summary>
                <ul>{[...attachedCases].map(id => <li key={id}><code>{id}</code></li>)}</ul></details> : <p>Für diese Stelle sind keine Fallbezüge verzeichnet.</p> : <p>Fallbezüge gehören zum aktuellen Modellstand.</p>}
              {linkedComparisons.map(item => <p key={item.id} className="impact-case-link">
                <a href={`?aussage=${encodeURIComponent(item.id)}#gegenprobe`}>Gegenprobe · {item.locator || 'Aussage'}</a>
              </p>)}
            </div>
          </div>
          <div className="impact-branch"><h3>Weitere Vorschriften</h3>
            {neighbors.length > 0 && <ul>{neighbors.map(item => <li key={item.number}>
              <a href={provisionUrl(law, item.number)}>§ {item.number} {law.toUpperCase()} {item.title}</a><small>Gemeinsames Normpaket · {item.reason}</small>
            </li>)}</ul>}
            {citations.length > 0 ? <details><summary>{citations.length} ausdrückliche Einzelverweise im Register</summary>
              <ul>{citations.map(item => <li key={item.number}><a href={provisionUrl(law, item.number)}>§ {item.number} {item.title}</a> <q>{item.quote}</q></li>)}</ul>
            </details> : <small>Keine Einzelverweise mit ausdrücklicher Gesetzesabkürzung im durchsuchten Register gefunden.</small>}
          </div>
        </div>
      </div>
      <details className="feature-disclosure">
        <summary>Prüfbedarf und Quellen des Fassungsvergleichs</summary>
        <p>Die Verknüpfungen markieren Prüfbedarf. Dieses Archiv vergleicht den Wortlaut zweier Quellenstände.</p>
        <ul className="version-meta">
          {[older, newer].map(meta => <li key={meta.id}>{meta.url ? <a href={meta.url}><code>{meta.id}</code></a> : <code>{meta.id}</code>}</li>)}
        </ul>
        {[['Regelkennungen', change.affectedRuleIds], ['Beispielfälle', change.affectedExampleCaseIds],
          ['Theoreme', change.affectedLeanTheorems], ['Schnittstellen-Aussagen', change.viaInterfaceStatements]].map(([label, names]) =>
          Array.isArray(names) && names.length > 0 && <details key={label as string}>
            <summary>{label} im Vergleichsbericht · {names.length}</summary>
            <ul>{names.map(name => <li key={name}><code>{name}</code></li>)}</ul>
          </details>)}
      </details>
    </section>
  );
}
