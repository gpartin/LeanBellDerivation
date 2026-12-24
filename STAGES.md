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

## v1.43.0 · Standalone backport of LeanPool #1511

C19Workspace indexed BellExclusionSource at 4a50eb21eecf9b338ebbf20a9a1ce8cc22914aed
and refreshed public discovery. Keep CornerPair.full_sector, CornerPair.no_sum_decision,
DirectExclusion.native_zero and all eight published statements. Reuse the merged
proof organization from 3c51ce2acb316e4344448d6b2fa16361eeaee91c.
Keep Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 for AlternatingMap.eq_smul_basis_det.
Reuse cubicalCoboundaryAxis and both embedding injections from LeanDiracDerivation
3dea633b9ffa47e35a7635211b951ea493977ada. Prove signed insertion on active axes locally
in place of the downstream Tau Ceti interface. Use C19Born.Optics.quarter, C19Born.run
and C19Born.areaLap from LeanBornRuleDerivation c930649f21c6e2b3b2f2c90aeff3a74fea681242.
Retain the V3.7 wedge from C19Core 256162ba4119650411258c4776638458ad21a481,
the C19 neighbor rule, complex triples, two initial layers and free updates.
No action, unit, preparation, detector or dependency changes.

Test at fixed momentum in each positive-energy copy. Distinguish arbitrary real
steps in identities from strictly positive steps in response and uniqueness.
Check the published signatures against the standalone declarations and trace
their dependencies. The response to repeated input need not vanish.
No physical occupancy inference or continuum approximation.

### Relationship to the reviewed port

The [merged proof](https://github.com/LeanPool/lean-pool/tree/3c51ce2acb316e4344448d6b2fa16361eeaee91c/LeanPool/C19Exclusion)
uses [Tau Ceti's exterior coordinates](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/LinearAlgebra/ExteriorAlgebra/Coordinates.lean#L95-L190).
Here `Bits.insert_ordered` proves the sign locally for any linearly ordered axis type.
Removing the smaller axis changes the count below the larger one by one.
The reverse removal leaves the smaller axis's count unchanged. The two orders
therefore have opposite signs. `Bits.coordinates_coboundary` checks this rule
against all eight corners. The rule acts on direction bits of a single word.

The [finite Fock construction](https://github.com/LeanPool/lean-pool/blob/4b710ecf594c19f0734730fd686141c3042ec5a4/LeanPool/FiniteRingFermionSupport/C174Fock.lean#L242-L245)
is a related independent calculation. The [Dirac decomposition](https://github.com/LeanPool/lean-pool/blob/4b710ecf594c19f0734730fd686141c3042ec5a4/LeanPool/LatticeDiracDerivation/SpinorSectorBasis.lean#L118-L128)
provides context for the two fixed copies. The [two earlier arrival contrasts](https://github.com/LeanPool/lean-pool/blob/4b710ecf594c19f0734730fd686141c3042ec5a4/LeanPool/C19Born/Memory.lean#L306-L324)
use separate readings. Here `CornerPair.live_record` evaluates an ordered determinant
on consecutive layers at a common site. At positive step size the coefficient
is nonzero, enabling the [Mathlib determinant identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Determinant.lean#L645-L652)
to classify all alternating scalar tests on the fixed sector.

### v1.43.0 verification

Lean 4.36.0 verified all 12 modules using the unchanged 14 dependency revisions.
`Audit.lean` checks the eight accepted statement types by applying the standalone
proofs directly. Its 42 dependency checks and module-wide axiom audit passed.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
All original public names remain available, including the original rotation
and determinant interfaces. C19Workspace's local reference search found no
external direct users of the two headline CornerPair theorems in its index.
