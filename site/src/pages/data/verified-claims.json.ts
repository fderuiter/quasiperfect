import type { APIRoute } from 'astro';
import { loadVerifiedClaims, loadVerifiedClaimsRaw } from '../../lib/manifests';

export const GET: APIRoute = () => {
  // Validate structure via loadVerifiedClaims() before emitting the canonical JSON bundle
  loadVerifiedClaims();
  const payload = loadVerifiedClaimsRaw();

  return new Response(payload, {
    status: 200,
    headers: {
      'Content-Type': 'application/json; charset=utf-8',
    },
  });
};
