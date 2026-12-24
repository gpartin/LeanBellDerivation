# Bell–CHSH proof plan · v0.1.0

Use Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the V3.7 research action from C19Core 256162ba4119650411258c4776638458ad21a481, unchanged. Its infinite-lattice formulation uses two complex triples per site, six faces of weight two and twelve edges of weight one, χ₀ = κ = 19 and B = 1. Two initial layers, synchronous updates, no boundary or imposed background. Time is in update indices and the step is real. No fit, sampling model or simulation.

1. **Propagation.** Reuse the variation and unique evolution in C19Born at c930649f21c6e2b3b2f2c90aeff3a74fea681242. Prove equality of both fields in a shrinking region for every free history from locally equal data. Use the actual neighbors, including edges, and both time layers.
2. **Separation.** Allow the preparation to encode two local setting choices. Prove that changing a distant setting outside a detector's past cannot affect its local record. Keep both the current and previous layer available to each detector.
3. **CHSH.** Test arbitrary bounded local readings on the same ensemble for all four setting pairs. Include ties and losses in the denominator. Derive the exact bound before averaging, then test it against 2√2.
4. **Spin comparison.** Use the same pinned Born project's spin results with Pauli 4d6ca526f85882fa2899958dbd1c8ad18bd9f071. Compare two preparation directions with two analyzer directions. Check the distinction between a single-system intensity contrast and a two-detector correlation. The former cannot stand in for joint records.

Keep the restrictions of C19Born.Memory.equal_weights_no_wins and C19Born.no_universal_half. No exclusive outcome or distribution is inferred from a channel weight. Track the source preparation, axes and detector dependencies explicitly.

## Reuse decisions

At the Born pin above, import `free`, `next_step` and `unique_step` for the full two-field action. Prove the missing finite dependence result for both layers. Reuse `Angles.realize`, `Angles.aligned_share`, `Angles.component_ratio` and `Optics.combined` for the comparison. These require a nonzero rest input and unit direction. Keep the positive-frequency restriction from Dirac 3dea633b9ffa47e35a7635211b951ea493977ada. Its mixed-sign counterexample precludes a general charge interpretation. No current identification, Lorentz estimate or cross-sector background equivalence is needed.

## Result and scope

All four proof stages compile. The separated-record target is ruled out under the stated experimental assumptions. The evidence is `C19Bell.comparison` in [the main module](LeanBellDerivation.lean).

**Issue** — The optical score cannot be recovered as a separated two-detector CHSH correlation under these assumptions.

**Why it matters** — The two calculations answer different experimental questions.

**Symptoms** — The separated score has magnitude at most 2. At least one of the four entries differs from the optical contrast by at least (√2 − 1)/2.

**Expected symptoms** — The target requires a score of 2√2 from two records per trial, with the same ensemble for every setting pair.

**Root cause** — The two-layer C19 update keeps a remote setting outside each detector's history for the specified interval. For each shared preparation, all four comparisons therefore use the same two possible bounded readings per side. Their CHSH combination cannot exceed 2 in magnitude. The optical experiment instead changes the incident pulse reaching the analyzer.

**Corrective action** — For any proposed counterexample, trace the setting changes back through both initial layers and check the common weights and the inclusion of every trial. Report precisely which premise changes before interpreting a larger score. Keep V3.7 unchanged.

## v1.42.0 · Pauli exclusion algebra from cubical Dirac modes

Discovery on BellSpinLocal at 6290139ffd2716b16d962a4bba634aa7c4e5683b
included the working tree, local preflight and refreshed public search.
Reuse SpinDimension.characterize (48a5eb26132bc928a57cff05e853821db8d89923),
Whole.nonzero (9ffeea78ee7fb81e7910e7ce66dcb4969cdefca6),
CornerPair.dirac_iff and verdict (45ffbf644a95aa53b449ca314700bca4c7bc6aee),
NativePair.labels (ed247c8144e19c03ed7e51cdaf52aa31b4aed1aa) and keep
DirectExclusion.native_zero (aad5a5d727b3ddc80192ed1ff75dea628ebd1382).
Apply these together to arbitrary positive shell words of one momentum and
one copy, then test whether a readout of the summed free history alone can
recover the ordered pair operator. Keep the ordered two-path control distinct.
The project pins C19Core 256162ba4119650411258c4776638458ad21a481
and Born c930649f21c6e2b3b2f2c90aeff3a74fea681242. V3.7, natural units,
complex triples, two layers, unrestricted C19 neighbors, arbitrary real time
step for the algebra. No dynamical occupation hypothesis or continuum limit.

The release groups these proofs into eight modules under LeanBellDerivation.Exclusion.
Directions and Modes establish signed incidence and the positive sector.
Addition and Propagation treat summed data and free evolution.
Paths and Record evaluate two ordered launches.
Comparison and Pairs prove the classification and the limits of summed inputs.
Run python verify.py to build the source and check dependencies and axioms.
