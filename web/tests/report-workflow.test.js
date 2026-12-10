import { expect, test } from 'bun:test';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { gzipSync } from 'node:zlib';
import { compileVisualContent } from '../lib/visual-content';

const visualize = fileURLToPath(new URL('../scripts/visualize.ts', import.meta.url));

test('a new partially modeled HGB section uses the live reports and gets a counterexample without a route change', () => {
  const root = mkdtempSync(join(tmpdir(), 'gll-live-reports-'));
  try {
    const reports = join(root, 'reports');
    const web = join(root, 'web');
    mkdirSync(reports);
    mkdirSync(web);
    const write = (name, value) => writeFileSync(join(reports, name), JSON.stringify(value));
    const source = { normSet: 'hgb-test-stand', sourceSha256: 'a'.repeat(64) };
    write('hgb-inventar.json', { normSet: source.normSet, books: { 1: 'Handelsstand' }, chapters: [{
      book: '1', title: 'Abschnitt', provisions: [{ paragraph: '999', title: 'Neue Norm', text: 'Satz der neuen Norm.',
        status: 'partial', xmlDocumentId: 'fixture-999' }],
    }] });
    const statement = { id: 'hgb.999.test', absatz: '1', satz: 1, nummer: null, status: 'modeled',
      excerpt: 'Satz der neuen Norm', leanRules: [], leanTheorems: [], caseIds: ['a', 'b'] };
    const bundle = { id: 'new-package', title: 'Neue Norm', leanModule: 'Test',
      sections: [{ paragraph: '999', xmlDocumentId: 'fixture-999', statements: [statement] }] };
    write('hgb-pakete.json', { ...source, paragraphCoverage: [{ paragraph: '999', linkedRules: true }], packages: [bundle] });
    const examples = ['a', 'b'].map(id => ({ id, description: id, asOf: 10, premises: [
      { label: 'Gemeinsame Annahme', evidence: 'yes', basis: 'casePremise' },
      { label: 'Entscheidende Annahme', evidence: id === 'a' ? 'yes' : 'no', basis: 'casePremise' },
    ], findings: [{ id: 'same-test', subject: 'same subject', outcome: 'Folge', status: id === 'a' ? 'supported' : 'refuted',
      eventAt: null, sources: [statement.id] }] }));
    writeFileSync(join(reports, 'hgb-pakete-faelle.json.gz'), gzipSync(JSON.stringify({ ...source, packages: [{ ...bundle, cases: examples }] })));
    const result = JSON.parse(execFileSync(process.execPath, [visualize, 'hgb', '999'], { cwd: web, encoding: 'utf8' }));
    expect(result.paragraphs).toEqual(['Satz der neuen Norm.']);
    expect(result.provision.snapshot).toBe(source.normSet);
    expect(result.panels.map(panel => panel.kind)).toEqual(['counterexample']);
    rmSync(join(reports, 'hgb-pakete-faelle.json.gz'));
    expect(() => execFileSync(process.execPath, [visualize, 'hgb', '999'], { cwd: web, stdio: 'pipe' })).toThrow();
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('a provision previously listed as repealed renders an addition with no older text', () => {
  const panel = compileVisualContent('bgb', '1849').panels.find(item => item.kind === 'amendment-impact');
  expect(panel.data.change.before.presence).toBe('listed_as_repealed_in_group');
  expect(panel.data.edits.every(edit => edit.kind === 'added')).toBe(true);
}, 45_000);
