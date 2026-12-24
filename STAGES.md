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

## v1.44.0 · Shared-corner spin correlation

Discovery and reuse before implementation on 39e246bafa7ef979f1dcf6d8280a97fdf894679b

- Reuse SharedCorner.live, recorded and substrate, SpinTest.other_axis,
  contrast_score, common_bound and mismatch. No change to the V3.7 equations.
- Reuse Optics.overlap_angle and Angles.realize, unique_axis and axis_unit_of_input
  from LeanBornRuleDerivation at c930649f21c6e2b3b2f2c90aeff3a74fea681242.
  Retain the C19Core pin 256162ba4119650411258c4776638458ad21a481,
  LeanPauliDerivation 4d6ca526f85882fa2899958dbd1c8ad18bd9f071 and
  LeanDiracDerivation 3dea633b9ffa47e35a7635211b951ea493977ada.
- The local NeighborPair.lean experiment (blob 264035fafe15211c9a8332e0ca534c316eab891b)
  supplies the two-component complement identity. Recheck that identity here.
  Its path coefficient differs. Use only the published shared-corner path.

1. On the infinite C19 lattice in lattice units retain both complex triples,
   the two original tips, previous quarter phases and any positive step h.
   Compute the squared memory record and its complementary substrate reading.
2. Form the signed contrast of the four spin preparations divided by total
   intensity. Prove positivity of the total and derive its angular dependence.
   The contrast is a readout convention. No random outcomes are assumed.
3. Compare the resulting table with bounded separated detector products
   under one common preparation average. Quantify any unavoidable discrepancy.

### What the shared corner establishes

`SingletLaw.correlation_law` gives the negative dot product for all nonzero
spinor inputs. `all_angles` constructs inputs for every real angle. The
common factor in the four intensities is (128 h⁶)² times both spinor
squared norms. Their sum equals twice this factor. The transfer gain of
the χ difference is 128 h⁶/19, explaining the factor 19² in
`joint_readout`. The Ψ contrast needs no χ calibration. The second
readout needs the one-input control as well as the shared run.

### Separated detector result

**Issue** — Can separated records give this exact angular curve?

**Why it matters** — The spin-singlet prediction concerns products of
two outcomes recorded in the same trial.

**Symptoms** — `SingletLaw.separated_gap` proves a discrepancy of at least
(√2 − 1)/2 at one or more of four settings, for any allowed detector pair.

**Expected symptoms** — Equality at all four settings requires a score of −2√2.

**Root cause** — Both inputs reach the common corner. For separated
detectors with each remote setting outside the local causal past, the
two local records factor by setting for each fixed preparation. A common
average over those preparations bounds the score magnitude by 2.

**Corrective action** — Keep the scope at intensity contrast. A proposed
separated mechanism must identify a failed premise of the bound using
the same trials and show how that change follows from the native setup.

## v1.45.0 · Shared χ memory and independent late choices

Discovery before implementation at 4fe36d655e0311bc8b1570210e24508033416d61

- Reuse SharedCorner.flow, live and recorded, layers, Trial.separated,
  contrast_score and mismatch. Generalize common_bound to preparation-dependent
  meters while keeping its public signature. SingletLaw.separated_gap used
  fixed meters. Here the entire pre-choice field pair can also inform each meter.
- Reuse C19Born.next, next_step, unique_step, run and unique_run at
  c930649f21c6e2b3b2f2c90aeff3a74fea681242. Keep C19Core unchanged at
  256162ba4119650411258c4776638458ad21a481. The public search also returned
  static clock and finite-time wake tests on other preparations. They do not
  identify which records two independently set detectors can share.
- Prove reversibility for both complex fields, then reconstruct the actual
  shared corner on layers 2 and 3 from any later consecutive pair. Check
  which later sites suffice. Use the same infinite V3.7 lattice, units,
  positive step, seed and full nonlinear C19 update as v1.44.0.
- Prove a separated bound with arbitrary common information chosen before the
  angles, then specialize to the continued shared-corner history. No extra
  register, signal or setting dependence in the common preparation average.

### Limit of shared memory

**Issue** — Does retained information about the collision reproduce the
spin-singlet law after the two independent choices?

**Why it matters** — Failure to preserve the interaction and failure to
reproduce separated detector products have different causes.

**Symptoms** — Two consecutive full states recover the signed matter
record and χ at the original corner for every finite delay. Even granting
the same complete pair to both meters leaves a score magnitude at most 2.

**Expected symptoms** — The four unit-axis pairs of the angle test require
−2√2 and zero discrepancy at every pair.

**Root cause** — Reversing the free step recovers the earlier layers.
The information is intact in the joint system. For any fixed pre-choice
state, the remote angle cannot affect the local trace within the stated
time window. The four products use just two local readings per side.

**Corrective action** — No improvement in storage alone changes this bound.
Check any proposed alternative against its causal time window, common
preparation average and local output rules. A setting signal reaching
the other detector would change the experiment. This result makes no
claim that a single detector or χ alone can reconstruct the joint past.

## v1.46.0 · Angle choices inside the substrate

Preflight at 0976f28cb2ea1d462cdd0a27303bbb0ab42ab0bb, including the
refreshed public index. Retain v1.45.0's V3.7, C19Core
256162ba4119650411258c4776638458ad21a481 and LeanBornRuleDerivation
c930649f21c6e2b3b2f2c90aeff3a74fea681242. No change to units, the
infinite lattice, C19, two free complex fields or the update.

1. Use SharedMemory.resume and C19Born.unique_run to factor any later
   deterministic choice through the complete two-layer state. Derive
   the statistical consequence for nonconstant events.
2. Use SharedMemory.reverse_step, Whole.translated, SharedCorner.controls,
   trace_eq and axis_bound to place three corner interactions in one free
   history, with both selectors one step later than the source. Read their
   bits as labels for the existing inputAxis and analyzerAxis. No setting
   drives a force. Keep the source trace fixed while varying the two bits.
3. Compare independent and correlated samples of those histories. The
   sampling laws are witnesses to logical possibilities only. Check the
   marginals so a mere bias of one dial cannot explain the difference.

SharedMemory.after_corner and angle_gap use a common preparation average.
They do not establish how that average is selected. The local MemoryGate.no_gate
and SpinTest.no_selector controls at 6290139ffd concern universal recognition
of spin preparations. No such recognition is needed for two fixed signals.

### Scope of the independence result

**Issue** — Can the equations select the actual joint statistics of the
source and the two later choices?

**Why it matters** — The separated Bell bound uses one preparation
average across the four setting pairs. Conditioning on a setting can
change that average when the source and choices are correlated.

**Symptoms** — Every nontrivial deterministic choice event depends on the
complete earlier lattice state. In the three-corner construction the full
source trace at the central site on layers 0–3 is independent of the joint
settings in the equal sample. In the parity sample that same independence
fails. Each of the eight preparations has positive weight in both samples.

**Expected symptoms** — A necessary statistical relation would have to
hold in every admitted sample, or follow from an independently established
rule selecting the preparations.

**Root cause** — Two initial layers fix one trajectory. They do not give
the frequencies of different preparations in a population. The source
trace omits parts of the lattice that determine the two selectors.

**Corrective action** — To predict a specific experiment, derive the
setting-conditioned source frequencies from an independently specified
preparation process. Compare the relevant shared variables across all
four settings. The illustrative parity counts cannot serve as evidence
for a physical mechanism or a singlet correlation.

## v1.47.0 · Repeated settings and preparation frequencies

Local and public preflight at 5e4c9a204aed896767185081557976aeaadbe896.
Retain the infinite C19 lattice and V3.7 action, two time layers,
complex triples and lattice units from v1.46.0. Use arbitrary positive
step size. No resets or sampling weights in the evolution.

- Reuse InternalChoice.bit, source, settings and four_choices. The two
  samples in distinction compare different ensembles. C19Born.no_universal_half
  at c930649f21c6e2b3b2f2c90aeff3a74fea681242 varies fresh launches. Here
  all times must belong to one C19Born.run from C19Core
  256162ba4119650411258c4776638458ad21a481.
- Check whether the selector is robust to initial data by interpolating
  both layers to a spatially uniform nonzero matter preparation. Prove the
  time dependence of its determinant and polynomial dependence on initial
  interpolation. Use Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  polynomial root finiteness to treat the entire infinite time series.
- Apply four_numbers to the common share of the two source classes across
  the four settings. Derive a necessary frequency contrast for the Bell
  target for fixed local responses to that bit. Do not infer sufficiency.

### Single-history result

**Issue** — Can the existing exact-zero selector and binary source alone
supply the singlet correlations by changing the preparation frequencies?

**Why it matters** — The earlier finite samples demonstrated freedom to
reweight solutions. They gave no mechanism for repeated measurements.

**Symptoms** — Along the tested line the parameters allowing all four
settings form a countable set. Whenever all settings do occur, the score
magnitude is at most 2 + 2(hi − lo) for source frequencies in [lo,hi].
It is also at most 2 + 8δ when all setting-conditioned local means are
bounded in magnitude by δ. The second bound survives arbitrary changes
of preparation frequency, including a sequence without limiting frequencies.

**Expected symptoms** — All four pairs must occur. Singlet outcomes have
zero local means within each pair and a score of magnitude 2√2 on the
chosen axes.

**Root cause** — The selector is discontinuous. Each determinant depends
polynomially on a real change of both initial layers. At the uniform
endpoint the matter inputs are the first two unit vectors and χ starts
axial at 19 on both layers. The determinant stays one because the spatial
differences vanish and the onsite push is parallel to the current vector.
Each site and time therefore has only finitely many zero parameters.
The countable union over all sites and times gives the coverage result.
The uniform endpoint is a mathematical witness, never an assigned
preparation frequency. No stability or total-energy claim follows.

Separately, for a binary common source s the product
(L(s,a) − L(false,a))(R(s,b) − R(true,b)) vanishes on every trial.
Averaging this identity within each setting pair leaves a factored
correlation when both local means vanish. The bound then follows from
four_numbers. This argument does not require the interpolation.

**Corrective action** — Keep the one-bit frequency route closed for the
full singlet target. A different proposal must identify which additional
local records are available to each detector, justify its setting readout
from the existing fields and test four-setting coverage and both local
means alongside the score. The exact unperturbed long-run counts of
the eight initial examples are not inferred by the sensitivity argument.

## v1.48.0 · Complete local detector histories

Preflight and reuse plan at 5fd6e984ed25557848b5edda84d38f701499de26,
including the public refresh. Keep the V3.7 action in C19Core
256162ba4119650411258c4776638458ad21a481, C19Born.run at
c930649f21c6e2b3b2f2c90aeff3a74fea681242, the infinite C19 lattice,
both complex triples, the existing units, positive step and settings.

1. Reuse InternalChoice.fill, world, four_choices and trace_eq. Derive
   which complete local transcripts can coincide by tracing each past
   through both initial layers. Give a geometric time window via axis_bound.
2. Generalize Repeated.binary_identity to measured products of arbitrary
   bounded local readings. Isolate the exact remainder from changes on
   both sides. Use four_numbers and above_two. Prove a bound for the
   actual eight preparations without giving a meter the source label or
   assuming common weights across settings.
3. For a single ongoing history retain every local layer starting at zero
   for each trial, using Repeated.visits and Covered. Check the necessary
   remainder for a balanced target and reuse exceptional_coverage.
   SharedMemory.angle_gap already covers setting-independent common
   memory. It cannot be applied blindly to samples grouped by their
   endogenous settings. No sampling distribution or outcome rule is added.

### Algebraic cross-check requested during the detector calculation

Follow-up discovery at the same revision 5fd6e984ed25557848b5edda84d38f701499de26.
Use CornerPair.exchange, native_memory, live_record and amplitude to
compute the four ordered coefficients. Normalize only by their measured
Euclidean norm. Test whether they factor into separate functions of the
two inputs. C19Pauli.mode_weight at 4d6ca526f85882fa2899958dbd1c8ad18bd9f071
is a single-mode result. RankMeter.impossible in the local research tree
concerns a combined input. Preserve two ordered paths at the common corner.
Neither normalization nor a nonfactorable bilinear readout proves that a
pair of separated particles was prepared.

### Result and scope

**Issue** — Can complete local records reproduce the shared-corner weights
as balanced joint counts with score magnitude 2√2?

**Why it matters** — The exchange sign in a response across preparations
does not establish two separated outcomes in one trial.

**Symptoms** — SingletCoefficients.singlet, not_product and axis_weights
give the normalized antisymmetric table. FullRecord.balanced and long_run
exclude the target on the eight preparations. FullRecord.sampling_gap and
exceptional_success constrain a single ongoing run.

**Expected symptoms** — All four setting pairs occur, both local binary
means vanish within each pair, and the measured agreements follow the
angular weights for the same source protocol.

**Root cause** — Within the eight preparations the source is binary.
For each fixed local setting the far selector cannot alter any part of
the local trace inside the proven window. Each trial therefore matches
one of two reference traces on at least one side. The product of both
deviations is zero. Reading more of those traces cannot change this.
On the ongoing path the exact-zero switches can also lose setting
coverage under arbitrarily small changes.

**Corrective action** — Check whether the common-corner preparation
itself produces outgoing local records with additional shared variation
and a native selector and reader. Require the joint counts, with no
postselection or fitted frequencies. Under independent settings and
local deterministic responses on common source data, the existing
Bell bound still applies. No separated Bell violation is established.

## v1.49.0 · Opposite sides of a shared spin preparation

Discovery at b62dde7742b455e7485109237269453a30f700ab with local
preflight and public refresh. Reuse C19Core at
256162ba4119650411258c4776638458ad21a481 and C19Born at
c930649f21c6e2b3b2f2c90aeff3a74fea681242. Infinite C19, native units,
positive step, both complex triples, unchanged V3.7. No stochastic
update, time evolution outside the native equations, or communicated dial.

1. Prove z reflection of SharedCorner.flow for the entire history via
   C19Born.next and the actual weighted neighbor permutation. Extend
   SharedCorner.relay and recorded to measure the signed record on
   both sides using Arrival.memory. Separate the two early arrivals
   from transmission of a later event.
2. Generalize InternalChoice.three_traces to arbitrary input spinors
   and local preparations. Use trace_eq and Trial.separated so dials
   can differ in the actual fields away from the source. Test the same
   incoming spin pair for each comparison. SharedMemory.after_corner
   uses common memory and unchanged outgoing fields. FullRecord.balanced
   uses only two source choices. Neither substitutes for this test.
3. Use trial_bound and a common part of four ensembles to bound the
   contribution of any setting dependence. Do not prescribe frequencies.
   DirectSpin.sharedBlind in the research tree concerns quadratic records
   of combined inputs. FacePairs.noSix concerns dimension. Neither
   addresses two local outcome histories. No physical electron or
   separated singlet claim follows from a signed coefficient alone.

### Result and scope

**Issue** — Does an exchange-sensitive common preparation supply a
separated score of magnitude 2√2 with independent choices?

**Why it matters** — The angle dependence of a local response needs
to be distinguished from products of outcomes measured in two places.

**Symptoms** — Opposite.reflected preserves reflection symmetry for all
updates of the source alone. Side.both and Outgoing.three_records give
one quarter of the center amplitude at each adjacent off-plane site.
Outgoing.joint_test proves global recoverability at any later step and
|CHSH| ≤ 2 under a common preparation average, on the same free histories.

**Expected symptoms** — Balanced outcomes with |CHSH| = 2√2, comparing
one product per pair of local readings without selection or messages.

**Root cause** — For fixed source and local preparation, changing the
other setting leaves every available local sample unchanged through
the read time. Four products therefore use only two possible local
answers per side for each preparation. Their signed sum has magnitude
at most two. A common average preserves that inequality regardless of
whether the local fields retain a strong or weak signal.

**Corrective action** — An alternative using correlated preparations
must derive their conditional frequencies independently. For finite
ensembles Outgoing.separated requires the common fraction of all four
groups to be at most 2 − √2. Clearing this condition alone would not
prove balanced outcomes, independence, or a Bell violation. The current
calculation makes no claim of entangled particles or a detector signal
at every distance.

## v1.50.0 · Reconstructing the spin record within each detector

Local preflight and public refresh at b63637f, with C19Core
256162ba4119650411258c4776638458ad21a481 and C19Born
c930649f21c6e2b3b2f2c90aeff3a74fea681242 unchanged. Use the same
infinite lattice, two complex triples, axial initial χ, native units,
positive step, two pulses and two live laboratory preparations as
Outgoing.experiment. No weighting, noise model or continuum limit.

1. Generalize C19Pauli.Receiver.first_response (4d6ca526f85882fa2899958dbd1c8ad18bd9f071)
   beyond a single basis vector. Follow both extremal x,z edge paths.
   Check that the χ background on each leading site is actually axial
   by the full update. Reuse layers, axis_bound and step_local.
2. Check the delayed local preparations on both occupied layers.
   Use InternalChoice.delayed and Outgoing.local_live to isolate
   possible contamination of those two paths. Recover the signed
   SharedCorner.record from a finite subset of each sheet. Distinguish
   extraction of the input spinors from propagation of a later interaction.
3. Test local readers with this reconstruction against the existing
   Bell bound on those same histories. SharedMemory.recover_local needs
   a whole neighborhood of the source. AxisBalance.window in the
   research checkout assumes a fixed combined reading. Neither gives
   this detector inversion. Preserve the distinctions between a
   spatially extended instrument, an individual site and a prepared pair.

### Result and scope

**Issue** — Can recovering the signed source relationship at each
detector produce 2√2 with no exchange of settings?

**Why it matters** — Global invertibility alone does not show that
either local region has the required data.

**Symptoms** — Readback.earlier excludes sensitivity before D+1.
Readback.received and recover reconstruct the pair, the signed area
and the χ difference from two sites of either plane at D+1.
Readback.local_test keeps the score at most two under a common average.

**Expected symptoms** — Two local bounded outputs per trial with
balanced binary frequencies and score magnitude 2√2.

**Root cause** — Each extreme edge carries one input. The pair
determines the signed area, so either side can infer it retrospectively.
The paths cannot relay the completed interaction at this time.
Reconstruction gives the two sides more shared information, while the
same four local functions still obey the pointwise Bell inequality.

**Corrective action** — A point detector would require a proof using
its own site history. Readback.timing rules out collecting these
particular samples at one site in the allotted window. A score beyond
two would also require changing a premise of the bound. No distribution
depending on settings, postselection or additional dynamics were used.

## v1.51.0 · One station cube

Preflight and public refresh at 78e4fe2a8f934b2b949b8daae2fa280e18addf90.
C19Core 256162ba4119650411258c4776638458ad21a481, C19Born
c930649f21c6e2b3b2f2c90aeff3a74fea681242 and C19Pauli
4d6ca526f85882fa2899958dbd1c8ad18bd9f071 remain pinned. Use
Outgoing.station on each side of the same infinite axial experiment,
both live triples, native units, positive step and D ≥ 7. No plane
aggregation, extra data from a distant site or timing adjustment.

1. Front.advance_edge assumes a unique incoming edge. Generalize to
   all paths at the first station arrival using Front.untouched and
   the actual C19 weights. LeanMetric.one_front assumes a single active
   neighbor. The uniform vacuum, Maxwell and exterior limit controls
   from the discovery report do not settle this multiple-path question.
2. Use Repeated.run_poly on the actual delayed lab initial data.
   Test distinguishability of the original SharedCorner.controls
   alternatives with a fixed first spin and a varying second spin.
   Check any restrictions on source class, apparatus and exact arithmetic.
3. Check exclusive channel selection along connected spin preparations.
   C19Born.joint_detector covers a different mirror-symmetric setup.
   Keep the local dial distinct from the outcome. Test native finite
   responses without inserting a threshold or giving the station a label.

### v1.51.0 result and limits

**Issue** — One-site discrimination is proved for the specified controls.
The requested single outcome has not been derived.

**Why it matters** — Identifying which preparation was sent and recording
one of two mutually exclusive outcomes are different tests.

**Symptoms** — Point.no_early and Point.dial_only separate setting from
response. Point.identifies fixes the first spinor and a finite library
for the second. Point.simultaneous proves distinction and two nonzero
spin projections together at D+1 for the up/down test, outside a finite
exceptional set of common laboratory scales. Both sides and every fixed
setting pair share the exclusion set at each fixed step and D. No bound
on conditioning or guarantee at the original scale follows.

**Expected symptoms** — A native outcome would require one distinguishable
record per trial, selected after arrival by the detector dynamics.

**Root cause** — Multiple C19 paths can deliver both spin components to
one site. Discrete updates of complex fields still depend continuously
on the launch angle. Point.Turn.tie and Point.Turn.station_alternatives
show why even a sign-changing continuous comparison cannot supply an
everywhere strict choice along the equal-strength turn. A tie at some
angle says nothing about its frequency. Both nonzero projections need
not be equally strong.

**Corrective action** — Check whether the unmodified detector develops
two distinct persistent records after first arrival and what happens to
tied preparations. A long-time limit need not be continuous. No threshold,
winner, distribution or additional detector state has been imposed.
The general unknown-pair reconstruction and Bell outcome gates stay open.

## v1.52.0 · One interaction of two full modes

Discovery and public refresh at 0e8b24d00effa25f3dc56e9ef2d3841b4f1def8d.
Keep the v1.51.0 pins, V3.7 action, C19, two complex triples, native
units, infinite lattice and free recurrence. No probability, detector
or evolution changes. Exact identities only.

1. Use C19Heisenberg.spinor and spinor_readings at
   2a47943df4a08d96b7f576be3936fb00bf2bd116 and LeanDirac's
   c19_complex_difference_is_transport_symbol and positive-frequency
   phase map at 3dea633b9ffa47e35a7635211b951ea493977ada. Check both
   full incoming positive shells using SpinDimension.characterize.
   Use the local Dirac pin, not the different public snapshot. The
   free tangent theorem does not warrant nonlinear electron stability.
2. Derive the interaction of opposite momenta and opposite spin inputs
   in one history. Check the centered initial velocity, live χ and
   Arrival.memory. FaceElectron.comparison (research 6290139ffd) warns
   against assuming the shell for later layers. Do not equate pointwise
   densities after superposition (PositiveFrequencyPacketScope).
3. Compare one pair of separated full modes against the joint singlet
   using Whole.product, not an imposed signed pair. Generalize
   Whole.full_pair beyond a swap test. CornerPair.verdict and
   Creation.no_exclusion concern separate algebraic tests. Apply the
   SharedMemory.angle_gap bound to continuations of the same history.
   Distinguish extended modes from localized outgoing particles.

For the packet control, reuse periodicPositiveNativePosition,
periodicPositiveNativeVelocity and the complete periodicCubicFourierBasis
from that Dirac pin, plus native_power from the Pauli pin above. Lift
periodic launch data to the infinite lattice. Check the initial centered
velocity site by site. Positions may be spatially separated, with the
positive-frequency velocity tails retained. Do not assume separated
support of the complete fields or free Dirac evolution at later times.

### v1.52.0 evidence and scope

**Issue** — A single freely interacting history has not been shown to
produce and deliver a joint singlet. The full-mode test gives a
negative result for the existing two-time corner mechanism.

**Why it matters** — A table of four separate preparation responses
does not describe the joint state emitted in any one trial.

**Symptoms** — Crossing.complete_inputs checks the initial four-component
equation and both cubical copies. Crossing.response proves a strict
change of both restoring coefficients. Crossing.no_ordered_area and
Crossing.across_sites give zero for every pair of sample layers in the
equal-energy counterpropagating family. PacketPair.action_plane checks
the distinct spatial area term for general periodic packet launches.
PacketPair.separated retains the existing local Bell bound.

**Expected symptoms** — One preparation should evolve into a nonzero
joint amplitude with the full singlet relations, preserved by separating
arms. This requires evidence beyond matching the four input controls.

**Root cause** — For the tested extended modes the C19 eigenvalues
agree, the density is uniform and the spins evolve with a common
multiplier. Time samples supply no independent second direction.
Independently of that special symmetry, a product of two local words
cannot supply the nonzero minor of the singlet. The Bell bound further
uses locality of responses and a common average over preparations.

**Corrective action** — A candidate mechanism must derive a joint
two-arm observable directly from one history and distinguish an effect
created by the interaction from correlations already present at launch.
An imposed subtraction of exchanged products would supply the target
by definition. To claim separated singlet statistics, identify which
premise of the proven bound fails in that measurement model. No physical
electron stability, scattering or Bell-violation claim is promoted.

## v1.53.0 · Single-word spin algebra

Local and public discovery at 8f63ff88a00e08d40bc3ad9e10459b72e3b0ec18.
Keep v1.51.0–v1.52.0 dependencies pinned. Native V3.7, both live complex
triples, infinite C19 lattice, lattice units, positive step, no detector.

1. Apply LeanDirac.cubicalBoundaryAxis (3dea633b9ffa47e35a7635211b951ea493977ada)
   twice to one word. Use Bits.relations and CornerPair.native_memory
   from this checkout. Extract all four components, normalize using
   their joint length, and expand with SpinDimension.mode in both
   slots. Check against Crossing.target only after extraction. Test
   an arbitrary word as a control for what the readout already forces.
2. Generalize Crossing.launch to independent momenta with its centered
   initialization, using Crossing.spectral, C19Heisenberg.spinor
   (2a47943df4a08d96b7f576be3936fb00bf2bd116) and C19Born.next_step
   (c930649f21c6e2b3b2f2c90aeff3a74fea681242). Check the one-history
   Ψ record against the superposition of isolated controls and the
   equal-energy obstruction. Keep the actual χ–Ψ action area distinct.
   DirectExclusion.order_error rules out assuming an ordered response
   from a symmetric sum alone. FaceElectron.comparison warns against
   assuming later shell membership. Use no pointwise packet-density
   identification, extra dynamics, singlet initial state or fitted data.

### v1.53.0 result and causal control

**Issue** — OneWord.one_history gives the normalized singlet in the
corner algebra. Dynamical production of a joint two-electron state
is unestablished.

**Why it matters** — The two indices refer to the order of contractions
on one word. Identifying them with two independent particle degrees
of freedom would be an additional physical claim.

**Symptoms** — OneWord.entries holds for every word. Unequal.record
and Unequal.nonzero give a nonzero factor for different launch energies.
OneWord.example_pair supplies a family at arbitrarily small momenta.
OneWord.equal_energy_control retains the zero result for the earlier
opposite-momentum family. OneWord.control proves a nonzero change in
Ψ but identical raw coefficients at the first joint update when
compared with the sum of isolated waves.

**Expected symptoms** — To attribute singlet production to the
interaction, a joint state derived from the fields must distinguish
production by the coupling from the same algebra on independent inputs.

**Root cause** — The two-axis exterior sector is one-dimensional.
Its ordered contractions fix the relative sign before the dynamics
are considered. At the tested update the extra joint force is parallel
to Ψ and hence invisible in its two-time area. Unequal energies alone
already give independent samples.

**Corrective action** — Require an independent derivation of the joint
spin coordinates from interacting fields, with an interaction-specific
contribution absent from the isolated comparison. Repeating this
normalization on a different nonzero word cannot establish that link.
The first-update control makes no assertion about later feedback.

## v1.54.0 · Where the singlet form enters

Local preflight at bf7e689bb4328eaa67d64132b239bd54b925b840. Retain
the v1.51.0–v1.53.0 package pins, infinite C19, two live complex triples,
native units and positive step. This is exact algebra without detectors.

1. Factor OneWord.localWord and OneWord.entry through the two ordered
   Ψ samples at any time. Use Bits.relations via OneWord.entries.
   Check the uncontracted products and the normalized result separately.
   A single product does not exhaust possible joint observables.
2. Apply C19Born.next_step (c930649f21c6e2b3b2f2c90aeff3a74fea681242)
   to derive the update of Arrival.memory. Test the actual spatial
   area on Unequal.path via Arrival.invariant. Keep χ ∧ Ψ distinct
   from the consecutive Ψ area. Contact.sign_controls and Noether
   density comparisons do not prove a sign of this time-dependent area.
3. Use Unequal.inputs, Unequal.extra and OneWord.control at the same
   momenta and step. Check preparation, interaction and isolated sum.
   Audit the origin of the normalized shape for arbitrary later samples
   even when the interaction does alter the unnormalized signal.

**v1.54.0 attribution result.** See Origin.trace, Origin.verdict and
Origin.balance. The first two samples include the acceleration used for
centered initialization. The spatial χ ∧ Ψ component with index 0 and
its C19 difference vanish on this entire launch (Origin.spatial).
Other components still enter the adjoint. For any free history write
Mₙ for Arrival.memory at n and n+1 at one site. The exact update is
Mₙ₊₁ = Mₙ − (2h²/19²) driveₙ₊₁. No assumption of a conserved M or a
nonvanishing signal at late times is needed.

- **Issue** — Attributing the singlet form to the extra joint interaction
  fails on the tested launch.
- **Why it matters** — A nonzero singlet in the readout alone cannot
  identify which operation produced the relative sign.
- **Symptoms** — Both prepared and updated readings are nonzero with
  equal magnitude. The first joint update differs from the isolated
  sum by −h²/2 in every ordered product at the origin.
- **Expected symptoms** — If the joint correction were necessary,
  removing it would destroy the singlet in this comparison.
- **Root cause** — The correction is symmetric. The corner contractions
  take the alternating part for every input, removing that correction.
- **Corrective action** — Retain the isolated control and the exact
  switch-on criterion. A stronger claim would need a joint quantity
  whose relative sign is fixed by evolution before this contraction.
  No change to the V3.7 equations or physical claim follows.

## v1.55.0 · Uniqueness under common cube turns

Preflight on BellExclusionSource 6705853c722d440b9fd6d6df7f387779b1ad3c17.
Exact algebra on the two spin indices of OneWord.Coeff. No new
dynamics, detector, time limit or boundary. Use the same infinite C19
V3.7 history and positive step as Origin.verdict for the comparison.

1. Import the actual finite turns from LeanDirac.LorentzSpin
   (3dea633b9ffa47e35a7635211b951ea493977ada) on both embeddings.
   Reuse the pinned spin convention of C19Pauli.both_copies
   (4d6ca526f85882fa2899958dbd1c8ad18bd9f071). Derive the action
   on both indices and solve for fixed tables without assuming exchange.
2. Determine which hypotheses on a linear readout force it to agree
   with Origin.trace up to scale. Test the difference between respecting
   rotations and returning only a rotation-invariant answer.
3. Compare the alternatives on the very same Unequal.path using
   OneWord.value and Origin.verdict. Retain C19Born at
   c930649f21c6e2b3b2f2c90aeff3a74fea681242 and C19Core at
   256162ba4119650411258c4776638458ad21a481. Do not mix newer public
   Dirac/Pauli pins. The packet density, boost, RankMeter and FaceElectron
   counterexamples preclude inferring an operational spin state from
   an arbitrary local sum. No such reconstruction is assumed.

**v1.55.0 result.** CommonTurn.both relates the upper spin indices to
both eight-corner embeddings for arbitrary lower components. This is
the induced spin action, with no claim about rotating the entire
history or transporting momentum. CommonTurn.line_fixed needs only
three finite cube turns even if each turn has its own overall factor.
CommonTurn.stays proves the converse for all angles. CommonTurn.whole_word
uses the existing transverse CornerPair.pair with arbitrary starting
word. CommonTurn.native_word applies the result on every pair of layers
and every site of the same free Unequal.path. Nonzero output is shown
for OneWord.output on the unequal-energy launch with unit root.

CommonTurn.on_word classifies linear invariant-output readers up to
scale. CommonTurn.unique_project fixes that scale by requiring the
reader to preserve invariant inputs. CommonTurn.from_geometry recovers
the original alternating coefficients from the sum of turns up to the
factor of two. No average is performed during native evolution.

- **Issue** — Unconditional uniqueness of the reader on the original
  two samples does not follow from common-turn symmetry.
- **Why it matters** — The uniqueness of a spin pattern and the choice
  of the data made available to a reader are different claims.
- **Symptoms** — CommonTurn.selection gives two results on one history.
  The ordered table is nonzero and changes under common turns. The
  contracted table is nonzero and invariant.
- **Expected symptoms** — If rotation compatibility alone selected the
  singlet, every compatible reader of the ordered data would give zero
  or an invariant pattern.
- **Root cause** — Keeping all ordered products commutes with rotations.
  Combining them into a single transverse corner word removes information
  that changes with direction.
- **Corrective action** — Keep the single-word premise explicit. An
  unconditional claim would require an independent argument that the
  relevant joint quantity factors through this word. No claim of
  physical entanglement or native selection is promoted.

## v1.56.0 · Bell–CHSH from one fixed word

Preflight on BellExclusionSource 78f5d3a96b645366a8750ba43cd1eebf1d119cc8.
Use the v1.55.0 pins and LeanHeisenbergDerivation
2a47943df4a08d96b7f576be3936fb00bf2bd116. Keep the infinite V3.7 C19
action, both complex triples and both time layers, native units, no
continuum approximation or detector simulation. Public Dirac, Heisenberg
and Pauli snapshots differ. No dependency upgrade is part of this proof.

1. Reuse OneWord.one_history, CommonTurn.native_word and the positive
   shell at launch. Do not replace the launch by four SharedCorner flows.
   The packet density and Noether counterexamples and FaceElectron
   comparison prohibit treating arbitrary native densities as spin weights.
2. Evaluate complex inner products on that same normalized coefficient
   table for all settings. Use C19Born.Optics.overlap_angle and
   SingletLaw.complement. Prove the total and both marginals without a
   setting-dependent source or an assumption about trial frequencies.
3. Derive a ceiling over arbitrary directions and exhibit attaining
   settings via SingletLaw.realize_axis. Connect the actual table to
   memory_bound and mismatch under the original Trial hypotheses.
   Audit the local and joint branches separately and together.

### v1.56.0 red-team findings

| Review question | Finding and disposition |
|---|---|
| Does the source depend on settings? | High risk in the old comparison. SingletLaw used four different flows and optical_score changed the pulse. FixedPair.bell holds one Unequal.path and one word fixed. An audit guard forbids dependencies on those other experiments. |
| Is the sign or magnitude a premise? | FixedPair.amplitude uses all four complex coefficients. Contraction gives the determinant. The algebra yields the sign, total, marginals and correlation. A sum of squares bounds all directions before evaluation of a maximizing set. |
| Could the source condition be empty? | FixedPair.example_family proves a witness at every positive step. The shell test applies at launch. The source consists of extended modes. |
| Does the local bound assume its conclusion? | The two initial layers must agree throughout the remote past in Trial. Local propagation then gives equality of local traces. Four bounded numbers and a common average give the bound. The average and setting assumptions are explicit. |
| Is the spin readout an extra law? | No change to V3.7. Use of the two-time corner word, the spin basis, and the squared magnitude as the weight define the observable. The comparison does not derive a unique outcome rule. |

**Scope audit of a stronger dynamical claim**

- **Issue** — A claim of a separated Bell violation from native evolution
  alone exceeds the theorem.
- **Why it matters** — Two local products and a joint squared amplitude
  describe different mathematical operations.
- **Symptoms** — FixedPair.gap bounds the mismatch from below by
  (√2 − 1)/2 in some setting for every allowed local model.
- **Expected symptoms** — An identification would give equality for all
  four settings on the same ensemble.
- **Root cause** — Local records factor by setting for each preparation.
  The joint contraction sums amplitudes before squaring. The native step
  supplies no identification of these operations in the proof.
- **Corrective action** — Report the Bell incompatibility and its
  assumptions. Any stronger identification must specify which local
  premise is relaxed and derive the replacement independently. Retain
  all earlier controls. No action change or physical promotion.
