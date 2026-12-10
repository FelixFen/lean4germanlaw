import { expect, test } from 'bun:test';
import { compileVisualContent } from '../lib/visual-content';

test('the same HGB reports supply different panels for different provisions', () => {
  const publication = compileVisualContent('hgb', '10');
  const access = compileVisualContent('hgb', '9');
  expect(publication.schemaVersion).toBe(1);
  expect(publication.citation).toBe('§ 10 HGB');
  expect(publication.paragraphs[0]).toContain('erstmalige Abrufbarkeit');
  expect(publication.panels.map(panel => panel.kind)).toEqual(['counterexample', 'case-timeline', 'audit']);
  expect(access.panels.find(panel => panel.kind === 'audit').data.reproduction).toContain('refs/heads/repro/hgb-register-audit-2e25993');
  expect(access.panels.some(panel => panel.kind === 'case-timeline')).toBe(false);
  expect(compileVisualContent('hgb', '99999')).toBeUndefined();
});
