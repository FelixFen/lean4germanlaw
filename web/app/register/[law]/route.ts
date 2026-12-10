import { indexFor } from '../../../lib/index-data';
import { laws } from '../../../lib/model';

export function generateStaticParams() {
  return laws.map(law => ({ law }));
}

export async function GET(_request: Request, { params }: { params: Promise<{ law: string }> }) {
  const { law } = await params;
  if (law !== 'hgb' && law !== 'bgb') return new Response(null, { status: 404 });
  return Response.json(indexFor(law).entries);
}
