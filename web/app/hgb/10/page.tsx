import CaseComparison from '../../../components/case-comparison';
import LawAuditView from '../../../components/law-audit';
import registerAudit from '../../../data/hgb-register-audit.json';
import type { LawAudit } from '../../../lib/audit-model';
import StatuteIndex from '../../../components/statute-index';
import { indexPageSize } from '../../../lib/index-search';
import sample from '../../../data/hgb-10.json';
import { indexFor } from '../../../lib/index-data';
import type { CaseStudy } from '../../../lib/model';

export default function PublicationPage() {
  const hgb = indexFor('hgb');
  const bgb = indexFor('bgb');
  const study = sample as CaseStudy;

  return (
    <>
      <a className="skip-link" href="#fallvergleich">Zum Fallvergleich springen</a>
      <header className="masthead">
        <div className="masthead-inner">
          <a className="wordmark" href="/hgb/10"><span aria-hidden="true">§</span>Normenexplorer</a>
          <nav aria-label="Seitenbereiche">
            <a href="#register">Register</a>
            <a href="#fallvergleich">Fallvergleich</a>
            <a href="#pruefung">Prüfungen</a>
          </nav>
          <a className="project-link" href="https://github.com/lukaskawerau/lean4germanlaw">German Legal Lean <span aria-hidden="true">↗</span></a>
        </div>
      </header>
      <div className="workspace">
        <StatuteIndex initial={hgb.entries.slice(0, indexPageSize)} counts={{ hgb: hgb.entries.length, bgb: bgb.entries.length }} />
        <main className="content" id="fallvergleich">
          <CaseComparison study={study} />
          <LawAuditView audit={registerAudit as LawAudit} initialSection="10"
            findingNames={{ 'actual-first-availability': 'Erstabrufbarkeit belegt', 'day-end-publication': 'Vermutung zum Tagesablauf',
              'earlier-publication': 'Früherer Abruf belegt', 'later-publication': 'Spätere Erstabrufbarkeit belegt' }}
            reproductionCommand={"cd web\nbun run audit:law audits/hgb-register.json data/hgb-register-audit.json --check"} />
          <footer className="source-note">
            <h2>Berichtsgrundlage</h2>
            <dl>
              <div><dt>HGB-Normenstand</dt><dd><code>{study.snapshot}</code></dd></div>
              <div><dt>BGB-Normenstand</dt><dd><code>{bgb.snapshot}</code></dd></div>
              <div><dt>Lean-Modul</dt><dd><code>{study.leanModule}</code></dd></div>
              <div><dt>Stand der HGB-Berichte</dt><dd><code title={study.revision}>{study.revision.slice(0, 12)}</code></dd></div>
            </dl>
            <p>Das Register zeigt die in den Berichten erfassten §§ mit Gesetzestext. Der Modellstatus bezieht sich auf die inventarisierten Aussagen der jeweiligen Fassung.</p>
          </footer>
        </main>
      </div>
    </>
  );
}
