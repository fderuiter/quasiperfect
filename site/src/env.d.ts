/// <reference types="astro/client" />

declare interface Buffer extends Uint8Array {
  writeBigUInt64BE(value: bigint, offset?: number): number;
}

declare const Buffer: {
  from(input: string, encoding?: 'utf-8'): Buffer;
  alloc(size: number): Buffer;
  compare(buf1: Uint8Array, buf2: Uint8Array): number;
};

declare module 'node:crypto' {
  export interface Hash {
    update(data: string | Uint8Array): Hash;
    digest(encoding: 'hex'): string;
  }
  export function createHash(algorithm: string): Hash;
  const crypto: {
    createHash: typeof createHash;
  };
  export default crypto;
}

declare module 'node:fs' {
  export interface Dirent {
    name: string;
    isFile(): boolean;
    isDirectory(): boolean;
  }
  export interface Stats {
    isFile(): boolean;
    isDirectory(): boolean;
  }
  export function existsSync(path: string): boolean;
  export function readFileSync(path: string, encoding: 'utf-8'): string;
  export function readFileSync(path: string): Buffer;
  export function readdirSync(path: string, options: { withFileTypes: true }): Dirent[];
  export function statSync(path: string): Stats;
  const fs: {
    existsSync: typeof existsSync;
    readFileSync: typeof readFileSync;
    readdirSync: typeof readdirSync;
    statSync: typeof statSync;
  };
  export default fs;
}

declare module 'node:path' {
  export const sep: string;
  export function dirname(p: string): string;
  export function join(...paths: string[]): string;
  export function relative(from: string, to: string): string;
  export function resolve(...paths: string[]): string;
  const path: {
    sep: typeof sep;
    dirname: typeof dirname;
    join: typeof join;
    relative: typeof relative;
    resolve: typeof resolve;
  };
  export default path;
}

declare module 'node:url' {
  export function fileURLToPath(url: string | URL): string;
}

declare const process: {
  env: Record<string, string | undefined>;
  cwd(): string;
};
