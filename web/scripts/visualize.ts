import { isLaw } from '../lib/model';
import { compileVisualContent } from '../lib/visual-content';

const [law, section, ...rest] = process.argv.slice(2);
if (!law || !isLaw(law) || !section || rest.length) throw new Error('Usage: bun run visualize <registered-law> <section>');

const content = compileVisualContent(law, section);
if (!content) throw new Error(`§ ${section} ${law.toUpperCase()} ist im Quelleninventar nicht verzeichnet.`);
console.log(JSON.stringify(content, null, 2));
