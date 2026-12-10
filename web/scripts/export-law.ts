import { readLawBundle, writeLawBundle } from './law-bundle';

const [law, revision, output, ...rest] = process.argv.slice(2);
if (!law || !revision || !output || rest.length) throw new Error('Usage: bun run export:law <law-key> <git-revision> <output-directory>');
const bundle = readLawBundle(law, revision);
writeLawBundle(law, bundle, output);
console.log(`Exported ${law.toUpperCase()} ${bundle.report.normSet} from ${bundle.revision} to ${output}`);
