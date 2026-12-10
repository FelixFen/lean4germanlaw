import { indexFor } from '../../../lib/index-data';
import { isLaw, laws } from '../../../lib/model';

export function generateStaticParams() {
  return laws.map(law => ({ law }));
}

export async function GET(_request: Request, { params }: { params: Promise<{ law: string }> }) {
  const { law } = await params;
  if (!isLaw(law)) return new Response(null, { status: 404 });
  return Response.json(indexFor(law).entries);
}
