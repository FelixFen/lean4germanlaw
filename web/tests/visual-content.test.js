import { expect, test } from 'bun:test';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const visualize = fileURLToPath(new URL('../scripts/visualize.ts', import.meta.url));
const archivedData = fileURLToPath(new URL('../data', import.meta.url));

test('the archived HGB reports supply different panels for different provisions', () => {
  const root = mkdtempSync(join(tmpdir(), 'gll-pinned-reports-'));
  try {
    const web = join(root, 'web');
    mkdirSync(web);
    symlinkSync(archivedData, join(web, 'data'), 'dir');
    const options = { cwd: web, encoding: 'utf8', stdio: 'pipe' };
    const render = section => JSON.parse(execFileSync(process.execPath, [visualize, 'hgb', section], options));
    const publication = render('10');
    const access = render('9');
    expect(publication.schemaVersion).toBe(1);
    expect(publication.citation).toBe('§ 10 HGB');
    expect(publication.paragraphs[0]).toContain('erstmalige Abrufbarkeit');
    expect(publication.panels.map(panel => panel.kind)).toEqual(['counterexample', 'case-timeline', 'audit']);
    expect(access.panels.find(panel => panel.kind === 'audit').data.reproduction).toContain('refs/heads/repro/hgb-register-audit-2e25993');
    expect(access.panels.some(panel => panel.kind === 'case-timeline')).toBe(false);
    expect(() => render('99999')).toThrow();
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 45_000);
