import { expect, test } from 'bun:test';
import { auditOutcomes } from '../lib/audit-checks';

const rule = { package: 'publication', section: '10', label: 'Zeitpunkte', alternatives: ['a', 'b'], scenarios: [] };
const result = (id, eventAt, subject = 'entry-1', status = 'supported') => ({ id, subject, status, eventAt });
const trial = (...findings) => ({ id: 'example', description: 'fixture', asOf: 10, findings });

test('two compatible findings for the same event time pass', () => {
  expect(auditOutcomes(rule, [trial(result('a', 1), result('b', 1))]).checks[0].status).toBe('pass');
});

test('different supported timestamps for the same subject flag the case', () => {
  const check = auditOutcomes(rule, [trial(result('a', 1), result('b', 2))]).checks[0];
  expect(check.status).toBe('fail');
  expect(check.detail).toContain('example');
});

test('different subjects and unresolved evidence stay distinct', () => {
  expect(auditOutcomes(rule, [trial(result('a', 1), result('b', 2, 'entry-2'))]).checks[0].status).toBe('pass');
  expect(auditOutcomes(rule, [trial(result('a', null, 'entry-1', 'open'))]).checks[0].status).toBe('review');
});

test('missed expected outcome fails even when there is no conflict', () => {
  const spec = { ...rule, scenarios: [{ id: 'example', label: 'Grenzfall', expected: { a: 'supported' } }] };
  expect(auditOutcomes(spec, [trial(result('a', null, 'entry-1', 'open'))]).checks[1].status).toBe('fail');
});
