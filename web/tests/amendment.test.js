import { expect, test } from 'bun:test';
import { compareParagraphs } from '../lib/amendment';

test('an inserted subsection is distinguished from unchanged wording at new numbers', () => {
  const edits = compareParagraphs(['(1) Zugang.', '(2) Geschäftsfähigkeit.', '(3) Behörde.'],
    ['(1) Zugang.', '(2) Beglaubigte Abschrift.', '(3) Geschäftsfähigkeit.', '(4) Behörde.']);
  expect(edits.map(edit => [edit.kind, edit.before?.number, edit.after?.number])).toEqual([
    ['unchanged', '1', '1'], ['added', undefined, '2'], ['renumbered', '2', '3'], ['renumbered', '3', '4'],
  ]);
});

test('changed text keeps its locator and removed text stays visible', () => {
  const edits = compareParagraphs(['(1) Alt.', '(2) Fällt weg.'], ['(1) Neu.']);
  expect(edits.map(edit => edit.kind)).toEqual(['revised', 'removed']);
  expect(edits[1].before?.text).toBe('(2) Fällt weg.');
});
