export const REPO_BASE_URL = 'https://github.com/fderuiter/quasiperfect';

export function theoremSourceUrl(file: string): string {
  if (/^(?:NumberTheory|Quasiperfect|QuasiperfectCerts|Search)\//.test(file)) {
    return `${REPO_BASE_URL}/blob/main/${file}`;
  }
  return `${REPO_BASE_URL}/blob/main/ualbf-project/lean4-proofs/${file}`;
}

export function theoremSlug(name: string): string {
  return `thm-${name.toLowerCase().replace(/[^a-z0-9]+/g, '-')}`;
}
