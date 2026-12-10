import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import hgb from '../data/hgb-index.json';
import { coverageOf, type CoverageRow, type Entry, type Law, type LawIndex } from './model';

interface BgbInventory {
  source: { id: string };
  rows: {
    kind: string;
    book: number;
    label: string;
    paragraphKey: string;
    title: string;
    sourceStatus: string;
  }[];
}

let bgb: LawIndex | undefined;

function readReport(name: string) {
  return JSON.parse(readFileSync(resolve(process.cwd(), '../reports', name), 'utf8'));
}

function bgbIndex(): LawIndex {
  const inventory: BgbInventory = readReport('bgb-inventar.json');
  const report: { normSet: string; paragraphCoverage: CoverageRow[] } = readReport('bgb-pakete.json');
  if (inventory.source.id !== report.normSet) throw new Error('BGB inventory and report use different norm sets');

  const coverage = new Map(report.paragraphCoverage.map(row => [row.paragraph, row]));
  const divisions = new Map<number, string>();
  const books = new Map<number, string>();
  const entries: Entry[] = [];
  for (const row of inventory.rows) {
    if (row.kind === 'book') books.set(row.book, row.title);
    if (row.kind === 'heading' && row.label.startsWith('Abschnitt ')) divisions.set(row.book, row.title);
    if (row.kind !== 'paragraph' || row.sourceStatus !== 'text') continue;
    const evidence = coverage.get(row.paragraphKey);
    if (!evidence) throw new Error(`Missing coverage for § ${row.paragraphKey} BGB`);
    entries.push([row.paragraphKey, row.title, books.get(row.book) ?? '', divisions.get(row.book) ?? '', coverageOf(evidence)]);
  }
  return { snapshot: report.normSet, entries };
}

export function indexFor(law: Law): LawIndex {
  if (law === 'hgb') return { snapshot: hgb.snapshot, entries: hgb.entries as Entry[] };
  return bgb ??= bgbIndex();
}
