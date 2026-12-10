import { notFound } from 'next/navigation';
import type { Metadata } from 'next';
import AmendmentImpact from '../../../components/amendment-impact';
import CaseComparison from '../../../components/case-comparison';
import CounterexampleComparison from '../../../components/counterexample-comparison';
import { counterexamplesFor } from '../../../lib/counterexample-data';
import LawAuditView from '../../../components/law-audit';
import StatuteIndex from '../../../components/statute-index';
import { amendmentFor } from '../../../lib/amendment-data';
import { indexFor, provisionFor, statementLocator, supplementaryViews } from '../../../lib/index-data';
import { indexPageSize } from '../../../lib/index-search';
import { isLaw, laws, provisionUrl, sourceUrl, type Law } from '../../../lib/model';

type Params = Promise<{ law: string; section: string }>;

async function getProvision(params: Params) {
  const { law, section } = await params;
  if (!isLaw(law)) notFound();
  const item = provisionFor(law, section);
  if (!item) notFound();
  return item;
}

export async function generateMetadata({ params }: { params: Params }): Promise<Metadata> {
  const item = await getProvision(params);
  return { title: `§ ${item.section} ${item.law.toUpperCase()} · Normenexplorer`, description: item.title };
}

export default async function ProvisionPage({ params, searchParams }: { params: Params; searchParams: Promise<{ aussage?: string | string[] }> }) {
  const item = await getProvision(params);
  const { law, section } = item;
  const title = `§ ${section} ${law.toUpperCase()}`;
  const amendment = amendmentFor(item);
  const examples = counterexamplesFor(item);
  const query = await searchParams;
  const initialStatement = typeof query.aussage === 'string' ? query.aussage : undefined;
  const { timeline, audit } = supplementaryViews(item);
  const index = indexFor(laws[0]);
  const counts = Object.fromEntries(laws.map(key => [key, indexFor(key).entries.length])) as Record<Law, number>;
  const paragraphs = item.text.split(/\n+|(?<=\.)\s*(?=\(\d+[a-z]*\)\s+[A-ZÄÖÜ])/u).filter(text => text.trim());

  return (
    <>
      <a className="skip-link" href="#norm">Zum Gesetzestext springen</a>
      <header className="masthead">
        <div className="masthead-inner">
          <a className="wordmark" href="/"><span aria-hidden="true">§</span>Normenexplorer</a>
          <nav aria-label="Seitenbereiche">
            <a href="#register">Register</a>
            {amendment && <a href="#fassungsvergleich">Fassungen</a>}
            {timeline && <a href="#fallvergleich">Fallvergleich</a>}
            {examples.length > 0 && <a href="#gegenprobe">Gegenprobe</a>}
            {audit && <a href="#pruefung">Prüfungen</a>}
          </nav>
          <a className="project-link" href="https://github.com/lukaskawerau/lean4germanlaw">German Legal Lean <span aria-hidden="true">↗</span></a>
        </div>
      </header>
      <div className="workspace">
        <StatuteIndex initial={index.entries.slice(0, indexPageSize)} initialLaw={laws[0]} counts={counts} current={{ law, section }} />
        <main className="content" id="norm">
          <div className="provision-header">
            <div className="provision-path"><span>{law.toUpperCase()}</span><span aria-hidden="true">/</span><span>{item.division || item.book}</span></div>
            <h1>{title}</h1>
            {item.title && <p className="provision-title">{item.title}</p>}
          </div>
          <details className="statute-text" open={!timeline && !amendment}>
            <summary>Gesetzestext zu § {section}</summary>
            <div className="statute-body">
              {paragraphs.map((text, i) => <p key={i}>{text}</p>)}
              <a className="text-link" href={sourceUrl(law, section)}>Gesetze im Internet <span aria-hidden="true">↗</span></a>
            </div>
          </details>
          {amendment && <AmendmentImpact key={`${law}-${section}`} data={amendment} comparisonStatements={examples.map(example => example.statement.id)} />}
          {examples.length > 0 && <CounterexampleComparison key={`${law}-${section}-${initialStatement ?? ''}`} examples={examples} citation={title} snapshot={item.snapshot} initialStatement={initialStatement} />}
          {timeline && <CaseComparison key={`${law}-${section}`} study={timeline} />}
          {audit && <LawAuditView key={`${law}-${section}`} audit={audit.report} initialSection={section} reproductionCommand={audit.reproduction} />}
          {item.models.length > 0 && <section className="provision-model" aria-labelledby="model-title">
            <h2 id="model-title">Modell und Nachweise</h2>
            {item.models.map(model => <details key={model.id} className="feature-disclosure">
              <summary>{model.title} · {model.statements.length} Aussagen</summary>
              <ul>{model.statements.map(statement => <li key={statement.id}>
                <strong>{statementLocator(statement)}</strong> <q>{statement.excerpt}</q>
                {[...statement.leanRules, ...statement.leanTheorems].map(name => <code key={name}>{name}</code>)}
              </li>)}</ul>
              {model.relatedSections.length > 0 && <p>Gemeinsames Normpaket {model.relatedSections.map(target =>
                <a className="related-norm" key={target} href={provisionUrl(law, target)}>§ {target} {law.toUpperCase()}</a>)}</p>}
            </details>)}
          </section>}
          <footer className="source-note">
            <h2>Berichtsgrundlage</h2>
            <dl>
              <div><dt>Normenstand</dt><dd><code>{item.snapshot}</code></dd></div>
              <div><dt>XML-Dokument-ID</dt><dd><code>{item.documentId}</code></dd></div>
              {item.revision && <div><dt>Git-Revision</dt><dd><code title={item.revision}>{item.revision.slice(0, 12)}</code></dd></div>}
            </dl>
          </footer>
        </main>
      </div>
    </>
  );
}
