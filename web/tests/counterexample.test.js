import { expect, test } from 'bun:test';
import { findCounterexamples } from '../lib/counterexample';

const statement = { id: 's1', locator: 'Abs. 4 Satz 2 Nr. 2', excerpt: 'Beleg', cases: ['a', 'b', 'c'], theorems: [] };
const record = (id, status, evidence, options = {}) => ({
  id, description: id, asOf: 10, profile: 'baseline',
  premises: [
    { label: 'Derselbe Abrufzeitpunkt', basis: 'casePremise', evidence: 'yes' },
    { label: 'Erstmaliger Abruf belegt', basis: 'casePremise', evidence },
    { label: 'Erstmaliger Abruf belegt', basis: 'casePremise', evidence },
  ],
  findings: [{ id: 'later-publication', subject: 'entry', outcome: 'Spätere Erstabrufbarkeit belegt', status, eventAt: null, sources: ['s1'] }],
  ...options,
});

test('matches the same finding and highlights a premise change once', () => {
  const [pair] = findCounterexamples([statement], [record('a', 'supported', 'yes'), record('b', 'refuted', 'no')]);
  expect(pair.changes).toEqual([{ label: 'Erstmaliger Abruf belegt', left: ['yes'], right: ['no'] }]);
  expect(pair.shared.map(item => item.label)).toEqual(['Derselbe Abrufzeitpunkt']);
  expect(pair.outcomes[0].right.status).toBe('refuted');
});

test('does not present a different date, profile, or unrelated outcome as a controlled comparison', () => {
  const baseline = record('a', 'supported', 'yes');
  expect(findCounterexamples([statement], [baseline, record('b', 'refuted', 'no', { asOf: 11 })])).toEqual([]);
  expect(findCounterexamples([statement], [baseline, record('b', 'refuted', 'no', { profile: 'alternate' })])).toEqual([]);
  const unrelated = record('b', 'refuted', 'no');
  unrelated.findings[0].sources = ['s2'];
  expect(findCounterexamples([statement], [baseline, unrelated])).toEqual([]);
});
