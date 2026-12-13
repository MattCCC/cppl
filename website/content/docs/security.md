# Report a security issue

A proof-system vulnerability can be serious even when it does not execute malicious code. If a false claim is accepted as proven, other guarantees may depend on it.

## What should I report?

Examples include accepted false proofs, incorrect proof erasure, hidden trusted assumptions, ghost values influencing runtime code, stale proof evidence being accepted, and unsound memory or arithmetic verification. Traditional compiler vulnerabilities such as memory corruption or command injection also matter.

A verifier refusing a valid program is usually a correctness or coverage problem, not automatically a security vulnerability. If you suspect unsound acceptance, treat it as security-sensitive.

## How to report safely

Use the project's private reporting mechanism when available. Start with [GitHub Security](https://github.com/MattCCC/cppl/security) and the official security policy linked below. Do not publish exploit details before maintainers have had a chance to investigate.

Include the compiler version or commit, a minimal reproducer, your toolchain, the expected and actual result, and whether a false property was accepted. Mention any trusted assumptions, unsafe operations or runtime validation involved. Remove unrelated personal or confidential data.

## After reporting

Allow maintainers to assess the issue and coordinate disclosure. This page does not create a response-time commitment or replace the official security policy.

For ordinary documentation problems or feature requests, use the [contribution guide](/docs/contributing/).
