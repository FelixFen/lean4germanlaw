import { execFileSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { gunzipSync, gzipSync } from 'node:zlib';
import { evidenceCase, type EvidenceCase } from '../lib/counterexample';

export type NormInventory = { normSet: string } | { source: { id: string; sha256?: string } };

interface ReportSource {
  normSet: string;
  sourceSha256: string;
}

export interface EvidenceReport extends ReportSource {
  packages: { id: string; cases: EvidenceCase[] }[];
}

interface LawBundle<I extends NormInventory, R extends EvidenceReport> {
  revision: string;
  inventory: I;
  summary: ReportSource;
  report: R;
}

export function readLawBundle<I extends NormInventory = NormInventory, R extends EvidenceReport = EvidenceReport>(law: string, input: string): LawBundle<I, R> {
  if (!/^[a-z][a-z0-9-]*$/u.test(law)) throw new Error('Use a lowercase statute key');
  const git = (args: string[]) => execFileSync('git', args, { maxBuffer: 128 * 1024 * 1024 });
  const revision = git(['rev-parse', '--verify', '--end-of-options', `${input}^{commit}`]).toString().trim();
  const fromGit = (path: string) => git(['show', `${revision}:reports/${law}-${path}`]);
  const inventory: I = JSON.parse(fromGit('inventar.json').toString());
  const summary: ReportSource = JSON.parse(fromGit('pakete.json').toString());
  const report: R = JSON.parse(gunzipSync(fromGit('pakete-faelle.json.gz')).toString());
  const snapshot = 'normSet' in inventory ? inventory.normSet : inventory.source.id;
  const inventoryDigest = 'source' in inventory ? inventory.source.sha256 : undefined;
  if (!report.sourceSha256 || snapshot !== report.normSet || summary.normSet !== snapshot ||
      summary.sourceSha256 !== report.sourceSha256 || (inventoryDigest && inventoryDigest !== report.sourceSha256)) {
    throw new Error(`${law.toUpperCase()} inventory, report and case archive must describe the same source snapshot`);
  }
  return { revision, inventory, summary, report };
}

export function writeLawBundle(law: string, bundle: LawBundle<NormInventory, EvidenceReport>, output: string) {
  const { inventory, summary, revision, report } = bundle;
  const corpus = gzipSync(JSON.stringify({ inventory, report: summary, revision }));
  const evidence = gzipSync(JSON.stringify({ normSet: report.normSet, sourceSha256: report.sourceSha256,
    packages: report.packages.map(item => ({ id: item.id, cases: item.cases.map(evidenceCase) })),
  }));

  mkdirSync(output, { recursive: true });
  writeFileSync(join(output, `${law}-corpus.json.gz`), corpus);
  writeFileSync(join(output, `${law}-case-evidence.json.gz`), evidence);
}
