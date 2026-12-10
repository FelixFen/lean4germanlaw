export const indexPageSize = 12;

export function normalizeSearch(value: string) {
  return value.toLocaleLowerCase('de').replaceAll('ß', 'ss').normalize('NFD')
    .replace(/\p{Diacritic}/gu, '').replace(/[^a-z0-9]+/g, ' ').trim();
}
