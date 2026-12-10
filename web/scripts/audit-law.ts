import { execFileSync } from 'node:child_process';
import { createReadStream, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { gunzipSync } from 'node:zlib';
import { auditOutcomes, type OutcomeCheck, type ReportCase } from '../lib/audit-checks';
import type { AuditCheck, AuditClaim, AuditScenario, AuditSection, CitationEdge, ImportEdge, LawAudit } from '../lib/audit-model';

interface AuditConfig {
  title: string;
  law: string;
  revision: string;
  leanRegistry: { module: string; packages: string | Record<string, string>; normSet: string };
  sections?: string[];
  sectionRange?: [from: string, to: string];
  citations?: Omit<CitationEdge, 'basis'>[];
  outcomeChecks?: OutcomeCheck[];
}

interface Provision {
  paragraph: string;
  text: string;
  title: string;
  xmlDocumentId: string;
}

interface InventoryRow {
  kind: string;
  sourceStatus: string;
  paragraphKey: string;
  xmlId: string;
  text: string;
  title: string;
}

interface Claim {
  id: string;
  absatz: string | null;
  satz: number | null;
  nummer: string | null;
  excerpt: string;
  status: string;
  leanRules: string[];
  leanTheorems: string[];
  caseIds: string[];
}

interface Package {
  id: string;
  leanModule: string;
  proofModules?: string[];
  sections: { paragraph: string; xmlDocumentId: string; statements: Claim[] }[];
  cases: ReportCase[];
}

interface ArchivedReport {
  schemaVersion: number;
  normSet: string;
  sourceSha256: string;
  packages: Package[];
}

const [configPath, outputPath, ...flags] = process.argv.slice(2);
if (!configPath || !outputPath || flags.some(flag => flag !== '--check')) {
  throw new Error('Usage: bun run audit:law <config.json> <output.json> [--check]');
}
const config: AuditConfig = JSON.parse(readFileSync(configPath, 'utf8'));
const leanName = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
const registry = config.leanRegistry;
if (!/^[a-z][a-z0-9-]*$/.test(config.law) || !registry || ![registry.module, registry.normSet].every(name => leanName.test(name))) {
  throw new Error('Use a lowercase statute key and a Lean registry module with qualified package and snapshot names');
}

const maxBuffer = 128 * 1024 * 1024;
const repository = execFileSync('git', ['rev-parse', '--show-toplevel'], { encoding: 'utf8' }).trim();
const git = (args: string[]) => execFileSync('git', args, { cwd: repository, maxBuffer });
const revision = git(['rev-parse', '--verify', '--end-of-options', `${config.revision}^{commit}`]).toString().trim();
const source = (path: string) => git(['show', `${revision}:${path}`]);
const report: ArchivedReport = JSON.parse(gunzipSync(source(`reports/${config.law}-pakete-faelle.json.gz`)).toString());
const inventory: { normSet?: string; source?: { id: string }; chapters?: { provisions: Provision[] }[]; rows?: InventoryRow[] } =
  JSON.parse(source(`reports/${config.law}-inventar.json`).toString());
if (![1, 2].includes(report.schemaVersion) || !report.normSet || (inventory.normSet ?? inventory.source?.id) !== report.normSet) {
  throw new Error('Inventory and full package report must use the same source snapshot');
}
const inventoryRows = inventory.chapters?.flatMap(chapter => chapter.provisions) ?? inventory.rows
  ?.filter(row => row.kind === 'paragraph' && row.sourceStatus === 'text')
  .map(row => ({ paragraph: row.paragraphKey, xmlDocumentId: row.xmlId, text: row.text, title: row.title }));
if (!inventoryRows) throw new Error('Expected an inventory with rows or chapters[].provisions');
const provisions = new Map(inventoryRows.filter(row => row.paragraph && row.text).map(row => [row.paragraph, row]));
const numbers = [...provisions.keys()];
let selected = config.sections ?? numbers;
if (config.sectionRange) {
  const [from, to] = config.sectionRange.map(number => numbers.indexOf(number));
  if (config.sections || from < 0 || from > to) throw new Error('Use an ordered sectionRange or an explicit sections list');
  selected = numbers.slice(from, to + 1);
}
const scope = new Set(selected);
if (!scope.size || [...scope].some(section => !provisions.has(section))) throw new Error('Audit scope includes a section without source text');

const normalize = (text: string) => text.replace(/\s+/gu, ' ').trim();
const rules = new Set<string>();
const theorems = new Set<string>();
const moduleSections = new Map<string, Set<string>>();
const selectedPackages = new Map<string, Package>();
const sections = new Map<string, AuditSection>();
const claimIds = new Set<string>();
const claimsBySection = new Map<string, number>();
const checks: AuditCheck[] = [];
for (const section of scope) {
  const provision = provisions.get(section)!;
  sections.set(section, { section, title: provision.title, documentId: provision.xmlDocumentId, claims: [] });
}
for (const bundle of report.packages) {
  const cases = new Set(bundle.cases.map(item => item.id));
  for (const section of bundle.sections) {
    const view = sections.get(section.paragraph);
    if (!view) continue;
    selectedPackages.set(bundle.id, bundle);
    for (const module of [bundle.leanModule, ...(bundle.proofModules ?? [])]) {
      if (!leanName.test(module)) throw new Error(`Unsupported Lean module ${module}`);
      if (!moduleSections.has(module)) moduleSections.set(module, new Set());
      moduleSections.get(module)?.add(section.paragraph);
    }
    const provision = provisions.get(section.paragraph)!;
    for (const claim of section.statements) {
      if (claimIds.has(claim.id)) throw new Error(`Duplicate statement ${claim.id}`);
      claimIds.add(claim.id);
      const cite = [claim.absatz && `Abs. ${claim.absatz}`, claim.satz && `Satz ${claim.satz}`, claim.nummer && `Nr. ${claim.nummer}`].filter(Boolean).join(' ');
      const projection: AuditClaim = { id: claim.id, cite, excerpt: claim.excerpt, status: claim.status,
        rules: claim.leanRules, theorems: claim.leanTheorems, cases: claim.caseIds.length };
      view.claims.push(projection);
      claim.leanRules.forEach(rule => rules.add(rule));
      claim.leanTheorems.forEach(proof => theorems.add(proof));
      const anchored = section.xmlDocumentId === provision.xmlDocumentId && normalize(provision.text).includes(normalize(claim.excerpt));
      const missingCases = claim.caseIds.filter(id => !cases.has(id));
      if (!anchored || missingCases.length) {
        checks.push({ id: `anchor:${claim.id}`, label: 'Quellanker oder Fallbezug', section: section.paragraph, status: 'fail',
          detail: `${cite} · ${!anchored ? 'XML-Kennung oder Wortlaut weicht vom Inventar ab.' : ''} ${missingCases.length ? `Fall fehlt: ${missingCases.join(', ')}.` : ''}`.trim(),
        });
      } else {
        claimsBySection.set(section.paragraph, (claimsBySection.get(section.paragraph) ?? 0) + 1);
      }
    }
  }
}
for (const [section, view] of sections) {
  const verified = claimsBySection.get(section) ?? 0;
  checks.push({ id: `anchor-summary:${section}`, label: 'Quellanker und Fallbezüge', section,
    status: !view.claims.length ? 'review' : verified === view.claims.length ? 'pass' : 'fail',
    detail: view.claims.length ? `${verified} von ${view.claims.length} Aussagen mit Wortlaut, XML-Kennung und Fallbezügen abgeglichen.` :
      'Für diesen § liegt im gewählten Bericht noch keine registrierte Aussage vor.',
  });
}

function citationClause(text: string, locator: string) {
  const subsection = locator.match(/\bAbs\. (\d+)/)?.[1];
  if (!subsection) return { text, offset: 0 };
  const boundaries = [...text.matchAll(/(?:^|(?<=\.)|(?<=\s))\((\d+)\)\s+(?=[A-ZÄÖÜ])/gu)];
  const index = boundaries.findIndex(match => match[1] === subsection);
  if (index < 0) return { text: '', offset: 0 };
  const offset = boundaries[index].index;
  return { text: text.slice(offset, boundaries[index + 1]?.index), offset };
}

const citations: CitationEdge[] = [];
const reviewedOffsets = new Map<string, Set<number>>();
const citationMarks = /(?<!§)§{1,2}\s*(\d+[a-z]*)(?![a-z0-9])/gu;
for (const [index, reference] of (config.citations ?? []).entries()) {
  if (!scope.has(reference.from)) throw new Error(`Reference origin § ${reference.from} lies outside the audit scope`);
  const clause = citationClause(normalize(provisions.get(reference.from)!.text), reference.locator);
  const quote = normalize(reference.quote);
  const occurrence = clause.text.indexOf(quote);
  const marks = [...quote.matchAll(citationMarks)].filter(mark => mark[1] === reference.to);
  const anchored = occurrence >= 0 && marks.length > 0;
  const targetExists = provisions.has(reference.to);
  if (anchored) {
    const offsets = reviewedOffsets.get(reference.from) ?? new Set<number>();
    marks.forEach(mark => offsets.add(clause.offset + occurrence + mark.index));
    reviewedOffsets.set(reference.from, offsets);
  }
  if (anchored && targetExists) citations.push({ ...reference, basis: 'reviewed' });
  checks.push({ id: `citation:${reference.from}:${reference.to}:${index}`, label: 'Gesetzesverweis', section: reference.from,
    status: anchored && targetExists ? 'pass' : 'fail',
    detail: `§ ${reference.from} ${reference.locator} → § ${reference.to}. ${anchored ? 'Wortlaut belegt.' : 'Wortlaut oder Zielangabe am angegebenen Absatz fehlt.'} ${targetExists ? 'Ziel-§ im Normenstand vorhanden.' : 'Ziel-§ fehlt im Normenstand.'}`,
  });
}

// Only explicit statute abbreviations can be resolved without a reviewed source anchor.
const lawName = config.law.toUpperCase();
const explicit = new RegExp(String.raw`(?<!§)§(?!§)\s+(\d+[a-z]*)\s*(?:(?:Abs\.|Absatz|Satz|Nr\.|Nummer)\s+\d+[a-z]*\s*)*\b${lawName}\b`, 'gu');
for (const section of scope) {
  const text = normalize(provisions.get(section)!.text);
  const checked = reviewedOffsets.get(section) ?? new Set<number>();
  for (const match of text.matchAll(explicit)) {
    if (checked.has(match.index)) continue;
    checked.add(match.index);
    const [, target] = match;
    if (provisions.has(target)) {
      citations.push({ from: section, to: target, quote: match[0], locator: 'Einzelverweis', basis: 'explicit' });
    } else {
      checks.push({ id: `explicit:${section}:${match.index}`, label: 'Ziel eines Einzelverweises', section,
        status: 'fail', detail: `„${match[0]}“: Der Ziel-§ fehlt im Inventar mit Normtext.` });
    }
  }
  if ([...text.matchAll(citationMarks)].some(match => !checked.has(match.index))) {
    checks.push({ id: `unresolved:${section}`, label: 'Weitere Verweise', section, status: 'review',
      detail: 'Weitere Verweisstellen im Text. Darunter können Sammelverweise oder Verweise auf andere Rechtsquellen sein.' });
  }
}

const tmp = mkdtempSync(join(tmpdir(), 'normenaudit-'));
const toolchain = source('lean-toolchain').toString().trim();
const imports: ImportEdge[] = [];
try {
  const tracked = git(['ls-tree', '--name-only', revision]).toString().trim().split('\n');
  const leanPaths = tracked.filter(path => path.endsWith('.lean') || ['GermanLegalLean', 'lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json'].includes(path));
  execFileSync('tar', ['-xf', '-', '-C', tmp], { input: git(['archive', revision, ...leanPaths]), maxBuffer });

  const dependencies = new Map<string, string[]>();
  function directImports(module: string) {
    const known = dependencies.get(module);
    if (known) return known;
    const content = readFileSync(join(tmp, module.replaceAll('.', '/') + '.lean'), 'utf8');
    const names = [...content.matchAll(/^import\s+(GermanLegalLean\.[\w.]+)\s*$/gm)].map(match => match[1]);
    dependencies.set(module, names);
    return names;
  }

  const paths = new Map<string, ImportEdge>();
  for (const [start, origins] of moduleSections) {
    const seen = new Set([start]);
    const queue = [[start]];
    for (let cursor = 0; cursor < queue.length; cursor++) {
      const path = queue[cursor];
      const module = path[path.length - 1];
      for (const imported of directImports(module)) {
        if (seen.has(imported)) continue;
        seen.add(imported);
        const chain = [...path, imported];
        queue.push(chain);
        for (const target of moduleSections.get(imported) ?? []) {
          for (const origin of origins) {
            if (origin === target) continue;
            const key = `${origin}:${target}`;
            const existing = paths.get(key);
            if (!existing || chain.length < existing.modules.length) paths.set(key, { from: origin, to: target, modules: chain });
          }
        }
      }
    }
  }
  imports.push(...paths.values());

  const lake = process.env.LEAN_AUDIT_LAKE || 'lake';
  console.log(`Building ${registry.module} with ${toolchain} from ${revision.slice(0, 12)} in a temporary directory`);
  const environment = { ...process.env };
  delete environment.LEAN_PATH;
  const run = (binary: string, args: string[]) => execFileSync(binary, args, { cwd: tmp, maxBuffer, env: environment });
  const modules = new Set(['GermanLegalLean.Analysis.PackageReport', registry.module, ...moduleSections.keys()]);
  const registered = registry.packages;
  const bindings = typeof registered === 'string' ? [registered] : [...selectedPackages.keys()].map(id => registered[id]);
  if (bindings.some(name => !name || !leanName.test(name))) throw new Error('Missing or invalid Lean package binding in the selected scope');
  const packageList = typeof registry.packages === 'string' ? registry.packages : `[${bindings.join(', ')}]`;
  const declarations = new Set([...rules, ...theorems]);
  if ([...modules, ...declarations].some(name => !leanName.test(name))) throw new Error('Unsupported Lean module or declaration name');
  run(lake, ['build', ...[...modules].map(module => `+${module}`)]);

  // One Lean process for the whole scope. Stream package rows to keep wide scopes bounded.
  const replayPath = join(tmp, 'replay.jsonl');
  const runner = [
    ...[...modules].map(name => `import ${name}`),
    'private def gllRule {α : Sort u} (_ : α) : Unit := ()',
    'private def gllProof {p : Prop} (_ : p) : Unit := ()',
    ...[...rules].map(rule => `example : Unit := gllRule (@${rule})`),
    ...[...theorems].map(proof => `example : Unit := gllProof (@${proof})`),
    'def main (args : List String) : IO Unit := do',
    '  let path :: requested := args | throw (IO.userError "Missing replay path")',
    '  IO.FS.withFile path .write fun handle => do',
    `    handle.putStrLn ${registry.normSet}`,
    `    for bundle in (${packageList} : List GermanLegalLean.BGB.Package) do`,
    '      if requested.contains bundle.id then',
    '        handle.putStrLn (GermanLegalLean.PackageReport.packageJson bundle)',
  ];
  writeFileSync(join(tmp, 'NormAudit.lean'), `${runner.join('\n')}\n`);
  run(lake, ['env', 'lean', '--run', 'NormAudit.lean', '--', replayPath, ...selectedPackages.keys()]);

  let replayed = 0;
  let snapshotChecked = false;
  const remaining = new Set(selectedPackages.keys());
  const fields = (item: ReportCase) => ({ id: item.id, description: item.description, asOf: item.asOf,
    findings: item.findings.map(({ id, outcome, status, eventAt, sources, subject }) => ({ id, outcome, status, eventAt, sources, subject })),
  });
  const rows = createInterface({ input: createReadStream(replayPath), crlfDelay: Infinity });
  for await (const line of rows) {
    if (!snapshotChecked) {
      if (line !== report.normSet) throw new Error('Lean replay returned a different source snapshot');
      snapshotChecked = true;
      continue;
    }
    const live: Package = JSON.parse(line);
    if (!remaining.delete(live.id)) throw new Error(`Unexpected or repeated replay package: ${live.id}`);
    const bundle = selectedPackages.get(live.id)!;
    if (!isDeepStrictEqual(bundle.cases.map(fields), live.cases.map(fields))) {
      checks.push({ id: `replay:${bundle.id}`, label: 'Lean-Fallwiederholung', status: 'fail', detail: `Archiv und Lean-Lauf weichen für ${bundle.id} ab.` });
    } else replayed += live.cases.length;
  }
  if (!snapshotChecked) throw new Error('No Lean replay snapshot received');
  for (const id of remaining) {
    checks.push({ id: `replay:${id}`, label: 'Lean-Fallwiederholung', status: 'fail', detail: `Paket ${id} fehlt im Lean-Lauf.` });
  }
  const replayFailed = checks.some(check => check.id.startsWith('replay:'));
  checks.push({ id: 'lean-replay', label: 'Lean-Fallwiederholung', status: replayFailed ? 'fail' : replayed ? 'pass' : 'review',
    detail: `${replayed} Fälle in ${selectedPackages.size} Paketen neu ausgeführt und mit den archivierten Feststellungen und Zeitpunkten abgeglichen.`,
  });
  if (declarations.size) {
    checks.push({ id: 'lean-declarations', label: 'Lean-Regeln und Nachweise', status: 'pass',
      detail: `${declarations.size} verknüpfte Deklarationen im neu gebauten Lean-Projekt geprüft. Nachweise wurden als Beweise typgeprüft.` });
  }
} catch (error) {
  const stderr = typeof error === 'object' && error && 'stderr' in error ? String(error.stderr) : '';
  const stdout = typeof error === 'object' && error && 'stdout' in error ? String(error.stdout) : '';
  if (stderr || stdout) console.error(`${stdout}\n${stderr}`.trim());
  throw error;
} finally {
  rmSync(tmp, { recursive: true, force: true });
}

const scenarios: AuditScenario[] = [];
for (const outcome of config.outcomeChecks ?? []) {
  if (!scope.has(outcome.section) || !selectedPackages.has(outcome.package)) throw new Error(`Outcome check outside scope: ${outcome.package}`);
  const result = auditOutcomes(outcome, selectedPackages.get(outcome.package)!.cases);
  checks.push(...result.checks);
  scenarios.push(...result.scenarios);
}
const output: LawAudit = { schemaVersion: 1, title: config.title, law: config.law, revision, snapshot: report.normSet,
  sourceSha256: report.sourceSha256, leanVersion: toolchain, sections: [...sections.values()], citations, imports, checks, scenarios };
const json = `${JSON.stringify(output, null, 2)}\n`;
if (flags.includes('--check')) {
  if (readFileSync(outputPath, 'utf8') !== json) throw new Error('Audit differs from the checked-in report');
} else writeFileSync(outputPath, json);
const failed = checks.filter(check => check.status === 'fail');
console.log(`${sections.size} sections, ${claimIds.size} statements, ${checks.length} checks, ${failed.length} failed`);
for (const check of failed) console.error(`${check.id} ${check.detail}`);
if (failed.length) process.exitCode = 1;
