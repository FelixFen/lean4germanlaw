import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { gunzipSync } from 'node:zlib';
import { indexFor, visualizationSources } from '../lib/index-data';
import { laws } from '../lib/model';
import { compileVisualContent } from '../lib/visual-content';

const args = process.argv.slice(2);
if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
  throw new Error('Usage: bun run reports:sync [--check]');
}
const check = args[0] === '--check';
const output = resolve(process.cwd(), 'data/visualization-index.json');

function contentHash(path: string) {
  const data = readFileSync(resolve(process.cwd(), '..', path));
  const bytes = path.endsWith('.gz') ? gunzipSync(data) : data;
  return createHash('sha256').update(bytes).digest('hex');
}

interface LawIndex {
  law: string;
  snapshot: string;
  inputs: Record<string, string>;
  sections: string[][];
}

const indexes: LawIndex[] = laws.map(law => {
  const { snapshot, entries } = indexFor(law);
  const inputs = Object.fromEntries(visualizationSources(law).map(path => [path, contentHash(path)]));
  const sections = entries.map(([section]) => {
    const content = compileVisualContent(law, section);
    if (!content?.paragraphs.some(paragraph => paragraph.trim())) throw new Error(`Missing visual content for § ${section} ${law.toUpperCase()}`);
    return [section, 'statute', ...(content.provision.models.length ? ['lean-model'] : []), ...content.panels.map(panel => panel.kind)];
  });
  return { law, snapshot, inputs, sections };
});

// Keep one provision per line so adding a paragraph or a panel gives a small, reviewable diff.
const compiled = indexes.map(({ sections, ...metadata }) => `  {\n${Object.entries(metadata).map(([key, value]) =>
  `    ${JSON.stringify(key)}: ${JSON.stringify(value)},`).join('\n')}\n    "sections": [\n${sections.map(row => `      ${JSON.stringify(row)}`).join(',\n')}\n    ]\n  }`);
const data = `[\n${compiled.join(',\n')}\n]\n`;
if (check) {
  if (readFileSync(output, 'utf8') !== data) {
    throw new Error('Visualization index is stale. Regenerate the law reports, then run bun run reports:sync in web/ and commit the index.');
  }
} else {
  mkdirSync(dirname(output), { recursive: true });
  const temporary = `${output}.${process.pid}.tmp`;
  writeFileSync(temporary, data);
  renameSync(temporary, output);
}
for (const index of indexes) {
  console.log(`${index.law.toUpperCase()}: ${index.sections.length} provisions compiled${check ? ' (index matches)' : ''}`);
}
