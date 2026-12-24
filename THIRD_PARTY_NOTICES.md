## Pauli exclusion backport

The original LeanBellDerivation source is under the [MIT license](LICENSE).
The eight modules in `LeanBellDerivation/Exclusion` and the matching checks
in the SubmittedStatements section of Audit.lean adapt the reviewed
[LeanPool project](https://github.com/LeanPool/lean-pool/tree/3c51ce2acb316e4344448d6b2fa16361eeaee91c/LeanPool/C19Exclusion)
from PR #1511. Copyright (c) 2026 G. D. Partin. All rights reserved.
Copyright the Lean Pool contributors and the respective project authors.
LeanPool contributions are under the [Apache License, Version 2.0](LICENSE-LeanPool).
The upstream MIT notice remains in LICENSE.

For this standalone copy we changed the imports and module boundaries, reused the
pinned Born and Dirac interfaces, proved the signed insertion rule locally,
retained the original public names and converted the submitted statements
into audit checks. The LeanPool and Tau Ceti packages are not dependencies.

## Audit tools

The audit and verification tools follow LeanBornRuleDerivation at c930649f21c6e2b3b2f2c90aeff3a74fea681242. Its notice follows.

MIT License

Copyright (c) 2026 G. D. Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
