import { notFound } from 'next/navigation';
import type { Metadata } from 'next';
import AmendmentImpact from '../../../components/amendment-impact';
import CaseComparison from '../../../components/case-comparison';
import CounterexampleComparison from '../../../components/counterexample-comparison';
import LawAuditView from '../../../components/law-audit';
import StatuteIndex from '../../../components/statute-index';
import { indexFor, provisionFor, statementLocator } from '../../../lib/index-data';
import { compileVisualContent } from '../../../lib/visual-content';
import { indexPageSize } from '../../../lib/index-search';
import { isLaw, laws, provisionUrl, type Law } from '../../../lib/model';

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
  const { law, section } = await getProvision(params);
  const content = compileVisualContent(law, section);
  if (!content) notFound();
  const { provision: item, panels, citation, paragraphs, officialUrl } = content;
  const comparedStatements = panels.flatMap(panel => panel.kind === 'counterexample' ? panel.data.map(example => example.statement.id) : []);
  const query = await searchParams;
  const initialStatement = typeof query.aussage === 'string' ? query.aussage : undefined;
  const index = indexFor(laws[0]);
  const counts = Object.fromEntries(laws.map(key => [key, indexFor(key).entries.length])) as Record<Law, number>;

  return (
    <>
      <a className="skip-link" href="#norm">Zum Gesetzestext springen</a>
      <header className="masthead">
        <div className="masthead-inner">
          <a className="wordmark" href="/"><span aria-hidden="true">§</span>Normenexplorer</a>
          <nav aria-label="Seitenbereiche">
            <a href="#register">Register</a>
            {panels.map(panel => <a key={panel.kind} href={`#${panel.anchor}`}>{panel.label}</a>)}
          </nav>
          <a className="project-link" href="https://github.com/lukaskawerau/lean4germanlaw">German Legal Lean <span aria-hidden="true">↗</span></a>
        </div>
      </header>
      <div className="workspace">
        <StatuteIndex initial={index.entries.slice(0, indexPageSize)} initialLaw={laws[0]} counts={counts} current={{ law, section }} />
        <main className="content" id="norm">
          <div className="provision-header">
            <div className="provision-path"><span>{law.toUpperCase()}</span><span aria-hidden="true">/</span><span>{item.division || item.book}</span></div>
            <h1>{citation}</h1>
            {item.title && <p className="provision-title">{item.title}</p>}
          </div>
          <details className="statute-text" open={!panels.some(panel => panel.kind === 'case-timeline' || panel.kind === 'amendment-impact')}>
            <summary>Gesetzestext zu § {section}</summary>
            <div className="statute-body">
              {paragraphs.map((text, i) => <p key={i}>{text}</p>)}
              <a className="text-link" href={officialUrl}>Gesetze im Internet <span aria-hidden="true">↗</span></a>
            </div>
          </details>
          {panels.map(panel => {
            const key = `${law}-${section}-${panel.kind}`;
            switch (panel.kind) {
              case 'amendment-impact':
                return <AmendmentImpact key={key} data={panel.data} comparisonStatements={comparedStatements} />;
              case 'counterexample':
                return <CounterexampleComparison key={`${key}-${initialStatement ?? ''}`} examples={panel.data} citation={citation}
                  snapshot={item.snapshot} initialStatement={initialStatement} />;
              case 'case-timeline':
                return <CaseComparison key={key} study={panel.data} />;
              case 'audit':
                return <LawAuditView key={key} audit={panel.data.report} initialSection={section} reproductionCommand={panel.data.reproduction} />;
            }
          })}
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
