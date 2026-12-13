import { withBase } from './url';

export const SSR_THEOREM_PAGE_SIZE = 25;

export const VERIFIED_MANIFESTS_URL = withBase('/data/verified-manifests.json');

export interface VerifiedManifestTheorem {
  name: string;
  file: string;
  status: 'proven' | 'conjectural' | string;
  checksum: string;
  hypothesis_dependency?: string;
}

export interface VerifiedManifestsPayload {
  schema_version: string;
  theorems: VerifiedManifestTheorem[];
}

let cachedTheoremsPromise: Promise<VerifiedManifestTheorem[]> | null = null;

/**
 * Fetch and cache the complete theorem registry from the static build-time
 * `data/verified-manifests.json` endpoint. Shared across ProofGraphIsland
 * and TheoremExplorerIsland so the browser issues at most one request.
 */
export function loadVerifiedTheorems(url: string = VERIFIED_MANIFESTS_URL): Promise<VerifiedManifestTheorem[]> {
  if (!cachedTheoremsPromise) {
    cachedTheoremsPromise = fetch(url, { headers: { Accept: 'application/json' } })
      .then((response) => {
        if (!response.ok) {
          throw new Error(`HTTP ${response.status} while loading verified-manifests.json`);
        }
        return response.json() as Promise<VerifiedManifestsPayload>;
      })
      .then((payload) => {
        if (!payload || !Array.isArray(payload.theorems)) {
          throw new Error('verified-manifests.json is missing a valid "theorems" array');
        }
        return payload.theorems;
      })
      .catch((error: unknown) => {
        cachedTheoremsPromise = null;
        throw error instanceof Error ? error : new Error(String(error));
      });
  }
  return cachedTheoremsPromise;
}
