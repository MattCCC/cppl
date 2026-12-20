import { open, realpath } from 'node:fs/promises';
import { constants } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { resolve } from 'node:path';

const root = fileURLToPath(new URL('../', import.meta.url));

// Generated pages and assets must come from regular files in this site.
export async function readSiteFile(input, encoding) {
  const path = input instanceof URL ? fileURLToPath(input) : resolve(input);
  if (!path.startsWith(root) || await realpath(path) !== path) {
    throw Error(`Invalid site input: ${path}`);
  }
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const info = await file.stat();
    if (!info.isFile() || info.nlink !== 1 || info.size > 25 * 1024 * 1024) {
      throw Error(`Invalid site file: ${path}`);
    }
    return await file.readFile(encoding);
  } finally {
    await file.close();
  }
}
