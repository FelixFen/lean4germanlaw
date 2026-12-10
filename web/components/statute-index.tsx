'use client';

import { useEffect, useState } from 'react';
import { indexPageSize, normalizeSearch } from '../lib/index-search';
import { laws, sourceUrl, type Coverage, type Entry, type Law } from '../lib/model';

const filters = ['all', ...laws] as const;
type Filter = typeof filters[number];
const number = new Intl.NumberFormat('de-DE');
const coverageLabels: Record<Coverage, string> = {
  modeled: 'Alle inventarisierten Aussagen modelliert',
  linked: 'Mit verknüpften Regeln',
  unlinked: 'Ohne verknüpfte Regel',
};

export default function StatuteIndex({ initial, counts }: { initial: Entry[]; counts: Record<Law, number> }) {
  const [query, setQuery] = useState('');
  const [filter, setFilter] = useState<Filter>('all');
  const [limit, setLimit] = useState(indexPageSize);
  const [indexes, setIndexes] = useState<Partial<Record<Law, Entry[]>>>({});
  const [failed, setFailed] = useState<Partial<Record<Law, boolean>>>({});
  const [attempt, setAttempt] = useState(0);
  const tokens = normalizeSearch(query).split(' ').filter(Boolean);
  const lawHint = tokens.find((token): token is Law => token === 'bgb' || token === 'hgb');
  const scope = lawHint ?? filter;
  const terms = tokens.filter(token => token !== lawHint);
  const citation = /^\d+[a-z]*$/.test(terms[0] ?? '') &&
    (terms.length === 1 || /^(abs|satz|s|nr)$/.test(terms[1] ?? '')) ? terms[0] : null;
  const browsingFirstPage = !terms.length && scope !== 'bgb' && limit <= initial.length;
  const needsHgb = !browsingFirstPage && scope !== 'bgb' && !indexes.hgb;
  const needsBgb = !browsingFirstPage && scope !== 'hgb' && !indexes.bgb;

  useEffect(() => {
    const pending = laws.filter(law => law === 'hgb' ? needsHgb : needsBgb);
    if (!pending.length) return;
    const controller = new AbortController();
    for (const law of pending) {
      fetch(`/register/${law}`, { signal: controller.signal }).then(async response => {
        if (!response.ok) throw new Error('Das Register konnte nicht geladen werden.');
        const entries: Entry[] = await response.json();
        if (!controller.signal.aborted) setIndexes(current => ({ ...current, [law]: entries }));
      }).catch(() => {
        if (!controller.signal.aborted) setFailed(current => ({ ...current, [law]: true }));
      });
    }
    return () => controller.abort();
  }, [needsHgb, needsBgb, attempt]);

  const requested: readonly Law[] = scope === 'all' ? laws : [scope];
  const matches = requested.flatMap(law => {
    const entries = indexes[law] ?? (law === 'hgb' ? initial : []);
    return entries.filter(([section, title, book, division]) => {
      if (citation) return section.startsWith(citation);
      if (!terms.length) return true;
      const metadata = normalizeSearch(`${section} ${title} ${book} ${division}`);
      return terms.every(term => metadata.includes(term));
    }).map(entry => ({ entry, law }));
  });
  if (citation) matches.sort((a, b) => Number(b.entry[0] === citation) - Number(a.entry[0] === citation));
  const resultCount = terms.length ? matches.length : requested.reduce<number>((total, law) => total + counts[law], 0);
  const loading = (needsHgb && !failed.hgb) || (needsBgb && !failed.bgb);
  const error = (needsHgb && failed.hgb) || (needsBgb && failed.bgb);

  return (
    <aside className="register" id="register" aria-labelledby="register-title">
      <div className="register-heading">
        <h2 id="register-title">§-Register</h2>
        <form role="search" onSubmit={event => event.preventDefault()}>
          <label className="sr-only" htmlFor="statute-search">Paragraph, Titel oder Abschnitt suchen</label>
          <div className="search-box">
            <span className="search-icon" aria-hidden="true" />
            <input id="statute-search" type="search" placeholder="§ 10, Kaufvertrag …" value={query} onChange={event => {
              setQuery(event.target.value);
              setLimit(indexPageSize);
            }} />
          </div>
        </form>
        <div className="law-filters" role="group" aria-label="Gesetz filtern">
          {filters.map(law => (
            <button type="button" key={law} aria-pressed={scope === law} onClick={() => {
              if (lawHint) setQuery(query.replace(/\b(?:BGB|HGB)\b/gi, '').trim());
              setFilter(law);
              setLimit(indexPageSize);
            }}>{law === 'all' ? 'Alle' : law.toUpperCase()}</button>
          ))}
        </div>
        <p className="result-count" role="status">{loading ? 'Register wird geladen …' : error ? 'Register unvollständig geladen' : `${number.format(resultCount)} ${resultCount === 1 ? 'Norm' : 'Normen'}`}</p>
      </div>
      <div className="register-results" aria-busy={loading}>
        <ul className="results-list">
          {matches.slice(0, limit).map(({ law, entry: [section, title, book, division, coverage] }) => {
            const current = law === 'hgb' && section === '10';
            return (
              <li key={`${law}-${section}`}>
                <a className="statute-link" href={current ? '#fallvergleich' : sourceUrl(law, section)}
                  target={current ? undefined : '_blank'} rel={current ? undefined : 'noopener noreferrer'}
                  aria-current={current ? 'page' : undefined}>
                  <span className="result-cite">§ {section}<small>{law.toUpperCase()}</small></span>
                  <span className="result-text"><strong>{title || division || book}</strong>
                    {division && (title || book !== division) && <small>{title ? division : book}</small>}
                    <span className="sr-only">{coverageLabels[coverage]}{current ? '' : '. Gesetzestext öffnet in einem neuen Tab.'}</span>
                  </span>
                  {current ? <span className="result-arrow" aria-hidden="true">›</span> : <span className={`coverage-dot ${coverage}`} title={coverageLabels[coverage]} aria-hidden="true" />}
                </a>
              </li>
            );
          })}
        </ul>
        {!loading && !error && matches.length === 0 && <p className="register-message">Keine Treffer. Suchen Sie nach einem anderen § oder Stichwort.</p>}
        {error && <button className="more" type="button" onClick={() => { setFailed({}); setAttempt(current => current + 1); }}>Erneut laden</button>}
        {!loading && !error && resultCount > limit && <button className="more" type="button" onClick={() => setLimit(limit + indexPageSize)}>Weitere Normen anzeigen <span aria-hidden="true">↓</span></button>}
      </div>
    </aside>
  );
}
