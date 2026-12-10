export interface VersionMeta {
  id: string;
  providerBuildDate?: string;
  url?: string;
}

export interface VersionText {
  heading: string;
  presence: string;
  paragraphs?: string[];
  notes?: string[];
}

export interface VersionChange {
  paragraph: string;
  status: string;
  changedParts: string[];
  before: VersionText;
  after: VersionText;
  affectedStatements: string[];
  viaInterfaceStatements: string[];
  affectedRuleIds: string[];
  affectedExampleCaseIds: string[];
  affectedLeanTheorems: string[];
}

export interface VersionReport {
  older: VersionMeta;
  newer: VersionMeta;
  activeSnapshot: string;
  changes: VersionChange[];
}

interface TextUnit {
  text: string;
  body: string;
  number: string | null;
}

export interface ParagraphChange {
  kind: 'added' | 'removed' | 'renumbered' | 'revised' | 'unchanged';
  before?: TextUnit;
  after?: TextUnit;
}

function unit(text: string): TextUnit {
  const match = text.match(/^\s*\((\d+[a-z]*)\)\s*/u);
  return { text, number: match?.[1] ?? null, body: text.slice(match?.[0].length ?? 0).replace(/\s+/gu, ' ').trim() };
}

export function compareParagraphs(older: string[], newer: string[]): ParagraphChange[] {
  const left = older.map(unit);
  const right = newer.map(unit);
  const unused = new Set(left.keys());
  const matches = new Map<number, number>();

  // Match identical wording first so inserting a paragraph does not look like a rewrite of every later paragraph.
  for (const [index, after] of right.entries()) {
    const sameNumber = [...unused].find(i => left[i].body === after.body && left[i].number === after.number);
    const match = sameNumber ?? [...unused].find(i => left[i].body === after.body);
    if (match !== undefined) {
      matches.set(index, match);
      unused.delete(match);
    }
  }
  const edits: ParagraphChange[] = [];
  for (const [index, after] of right.entries()) {
    const matched = matches.get(index);
    if (matched !== undefined) {
      const before = left[matched];
      edits.push({ kind: before.number === after.number ? 'unchanged' : 'renumbered', before, after });
      continue;
    }
    const sameNumber = [...unused].find(i => left[i].number !== null && left[i].number === after.number);
    const unnumbered = after.number === null && left[index]?.number === null && unused.has(index) ? index : undefined;
    const revised = sameNumber ?? unnumbered;
    if (revised === undefined) edits.push({ kind: 'added', after });
    else {
      unused.delete(revised);
      edits.push({ kind: 'revised', before: left[revised], after });
    }
  }
  for (const index of unused) edits.push({ kind: 'removed', before: left[index] });
  return edits;
}
