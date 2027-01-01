# Bell–CHSH bounds and Pauli exclusion algebra

**LeanBellDerivation** contains two machine-checked derivations using the same
unchanged V3.7 equations on the C19 lattice.

| Derivation | What Lean proves | Start with |
|---|---|---|
| [Bell–CHSH](#bell-comparison) | Local products under a common preparation obey the sharp bound **2**. One fixed cubical spin table has sharp CHSH magnitude **2√2** under joint spin projection. | [`C19Bell.FixedPair.bell`](LeanBellDerivation.lean) |
| [Pauli exclusion algebra](#pauli-exclusion-algebra-from-cubical-dirac-modes) | Within one fixed positive-energy Dirac copy at one momentum, the pair operator vanishes for identical spins and is nonzero for opposite spins. | [`C19Bell.CornerPair.full_sector`](LeanBellDerivation/Exclusion/Pairs.lean) |

The distinction between **what cancels** and **what a detector measures** matters
in both proofs. The joint spin weights do not certify separate detector outcomes.
A vanishing pair operator alone does not establish a physical limit of one
electron per state.

[Verify both derivations](#reproduction) · [Proof stages](STAGES.md) · [Lean audit](Audit.lean) · [Pauli exclusion in LeanPool](https://github.com/LeanPool/lean-pool/pull/1511)

## Pauli exclusion algebra from cubical Dirac modes

Import `LeanBellDerivation.Exclusion.Pairs`. At fixed momentum in either positive-energy Dirac copy,
`C19Bell.CornerPair.full_sector` characterizes when two weighted cubical raises compose to zero.
For a nonzero first state this happens exactly when the second belongs to its complex span.
Opposite spins give a nonzero operator. The exchange sign follows from signed cubical incidence.

The signed pair is a mathematical test on two modes. The ordered experiment prepares
two distinct paths and reads the fields at a shared site on layers two and three.
The resulting record is the transverse determinant times `128 h⁶`. At a positive
time step, every complex bilinear scalar test on this fixed sector that vanishes
on repeated inputs is a unique multiple of the record.

| Question | What the proof establishes |
|---|---|
| What happens when a nonzero spin input is repeated? | For positive step size, the record vanishes while the matter field still differs from the one-launch control. |
| What about step zero? | Both records and the matter difference vanish. A constant zero reader then matches both orders. |
| Is one weighted raise enough? | For each copy and momentum, no single choice rule works for every nonzero spin input and its opposite-spin partner. |
| Can the sum alone recover the classification? | No predicate on the entire free history loaded solely from the sum works for all equal-strength inputs. |

These statements establish exclusion algebra. They leave open whether the free
evolution enforces a physical occupation limit. The proof uses the V3.7 equations
from the pinned dependencies without modifying them.

[LeanPool #1511](https://github.com/LeanPool/lean-pool/pull/1511) contains the
reviewed port. The standalone audit checks all eight accepted statements directly.
See [STAGES.md](STAGES.md) for the derivation and [the notices](THIRD_PARTY_NOTICES.md)
for source attribution, the original MIT license and the Apache-2.0 backport.

## Two complete Dirac modes in one free history

[DiracLaunch](LeanBellDerivation/DiracLaunch.lean) prepares the two
positive-energy inputs at momenta k and −k, one up and one down. At
launch the actual centered Ψ velocity gives the complete four-component
Dirac readout in each channel. Both eight-corner embeddings pass the
positive-energy test. χ starts at 19 with zero centered velocity. The
previous layer includes the full acceleration so that the centered
velocity is correct. The same initial data are used for all later steps.

[Crossing](LeanBellDerivation/Crossing.lean) proves the exact live
interaction. Write S for the C19 transport symbol at k and P for the
sum of the two matter intensities. The coefficient multiplying Ψ in
its restoring force is P + (1 + S/361)|χ|². The matter contribution to
χ's restoring coefficient is (1 + S/361)P. Adding the second wave
increases both coefficients. Reversing momentum leaves S unchanged.
At every layer a common complex multiplier scales both initial waves.
The relative spin pattern is fixed wherever that multiplier is nonzero.
The two-time Ψ area used in the shared-corner experiment is exactly
zero here, even for nonconsecutive samples. These are extended modes.
They do not describe two localized particles separating after collision.

[JointModes](LeanBellDerivation/JointModes.lean) checks two distinct
limits. First, even the alternating two-time expression across two
arbitrary sites vanishes for the extended pair. Second, for arbitrary
momenta and either choice of copies, the singlet table has a nonzero
two-by-two minor. Multiplying one complete word from each arm always
gives zero for every such minor. The target table enters only this
comparison. The calculation leaves joint field observables open.

[PacketPair](LeanBellDerivation/PacketPair.lean) also prepares two
arbitrary nonzero periodic position profiles on the infinite lattice.
It retains their full positive-frequency velocities, even where the
positions vanish. The four-component charge comparison is integrated
over a period. The transverse component of χ ∧ Ψ vanishes throughout
this launch family. The other components can still couple the waves.
For [separated readers](LeanBellDerivation.lean), each trial continues
one unmodified history after any waiting time. Even giving both sides
the joint pre-choice state, bounded local answers with a common
preparation average satisfy |CHSH| ≤ 2. This bound does not require
packets to persist or separate. Neither property is proved here.

## Spin singlet from a single cubical record

**Exact algebraic result.** [OneWord.entries](LeanBellDerivation/OneWord.lean)
applies two existing cubical boundary operations to one eight-entry
word. The four ordered transverse contractions give
`(0, w₆, −w₆, 0)`. The diagonal zeros and the relative sign follow
from cubical incidence. If w₆ is nonzero, division by the joint length
gives `(0, 1/√2, −1/√2, 0)` up to a common phase. Expanding the two
spin indices in complete Dirac bases gives the full singlet comparison
table, which cannot be a product of two words. In the common-momentum
sector, [sector_pair](LeanBellDerivation/SingleSinglet.lean) characterizes
exactly which pairs of complete modes give zero under the pair algebra.

**One history.** [Unequal](LeanBellDerivation/Unequal.lean) launches
unit up and down components with independent momenta k and l. Both
positive-energy four-component spinors and their cubical embeddings
are checked at launch from the same centered native data. For unequal
energies, [one_history](LeanBellDerivation/SingleSinglet.lean) obtains
the nonzero coefficient from Ψ at the origin on layers 1 and 2. It
uses one joint history for all four amplitudes. For a unit root entry,
step h, energy E and C19 transport symbol S, that coefficient is

`i h (E(k) − E(l)) + h² (S(k) − S(l))/2`.

**What caused the result?** The shape is a property of the two
contractions for any word. The dynamics supply the scalar. In
[control](LeanBellDerivation/SingleSinglet.lean), the joint second Ψ
sample differs from the sum of separately evolved samples by
`−(h²/2) Ψ₁`. This nonzero difference is parallel to the first sample.
All four coefficients **after contraction** are therefore unchanged in that comparison.
The test uses the two-time Ψ area, distinct from the action's χ ∧ Ψ
spatial area. It proves a singlet in the exterior-algebra readout.
It does not show that V3.7 creates an entangled two-electron state.
The inputs are extended modes. No localized collision is assumed.

### Which operation makes the singlet?

[Origin.trace](LeanBellDerivation/Origin.lean) compares the same data
before and after the corner operations. For Ψ samples u and v and a
unit root entry, the ordered products are Tᵢⱼ = uᵢ vⱼ. No rescaling of
that single product gives a nonzero singlet. The existing operations
give Tᵢⱼ − Tⱼᵢ exactly. Whenever this is nonzero, its normalized spin
pattern is the same for **any** samples, including later interacting ones.

[Origin.verdict](LeanBellDerivation/SingletOrigin.lean) checks the
unequal-energy example. The two initialized layers already give that
pattern before the first forward update. Their preparation includes
the native acceleration. The first step preserves the magnitude of the
coefficient. At the origin the difference between joint and summed
isolated evolution adds −h²/2 to **each ordered product**, which
disappears in the subtraction.

For any free history, Origin.balance and Origin.switch_on specify
when feedback can turn a zero reading into a nonzero one. The spatial
force must turn Ψ in the two selected components. A force along Ψ
drops out. The dynamics can affect the strength and phase of the
reading. The cubical readout fixes the singlet form. These statements
concern this particular construction and leave other joint observables open.

### Is the singlet readout unique?

**The spin pattern is unique given the combined corner record and
consistent spin rotations.** The equations leave the choice of record
open in this derivation.

1. [CommonTurn.invariant_iff](LeanBellDerivation/CommonTurn.lean) starts
   with four arbitrary complex amplitudes and turns both spin indices
   together. The only nonzero pattern preserved up to an overall factor
   is proportional to (0, 1, −1, 0). A half-turn about one cube axis
   and quarter-turns about the other two suffice for necessity. The
   converse holds for every angle about all three axes. The proof uses
   the existing Dirac rotations on the spin indices in both embeddings.
2. [CommonTurn.native_word](LeanBellDerivation/WordUniqueness.lean)
   shows why that symmetry applies. Turning both transverse inputs
   before combining them leaves **all eight** entries unchanged.
   A reader using only that word, with outputs that transform like two
   spins under the same turns, must return zero or the singlet pattern.
   This allows nonlinear readers. The existing reader is compatible
   and nonzero in the unequal-energy example.
3. [CommonTurn.unique_project](LeanBellDerivation/UniqueReadout.lean)
   identifies the unique complex-linear projection that commutes with
   the common half-turns, returns only invariant spin patterns and
   preserves those already invariant. Averaging the input and its three
   common half-turns gives this projection. For a unit root the existing
   corner contraction gives twice the projection, hence the same
   normalized pattern whenever nonzero.

The distinction matters before combining the inputs. On the **same**
free V3.7 history, retaining the four ordered products respects the
turns but gives a nonzero, non-invariant table (CommonTurn.selection).
Rotation symmetry alone does not require throwing away that information.
No field update, force or new state variable was introduced.

## Spin-singlet angular law at a shared corner

This earlier comparison uses four distinct preparations in
[SingletLaw.lean](LeanBellDerivation/SingletLaw.lean). The
[fixed-pair theorem](#bell-comparison) below uses one preparation.
For any two nonzero spinors and every positive time step, the normalized
contrast of the shared-corner intensities is **E = −a·b = −cos θ**.
Here θ is the angle between the spin axes. Aligned axes give −1, perpendicular
axes give 0 and opposite axes give +1.

For each axis choose the spinor and its existing opposite partner. Run the
four input pairs separately. Each intensity is the squared magnitude of the
same two-layer Ψ record at the common corner. Give equal signs a plus and
opposite signs a minus, then divide the signed sum by the total. Lean proves
the total is positive and the time step and both input strengths cancel.
This definition uses no angle, probability assignment or fitted parameter.

There is a second way to read the same contrast. The χ change against the
one-input control has a transfer coefficient 1/19 as large as the Ψ
coefficient. Converting the two amplitudes to the same units before squaring
gives exactly the complementary intensity. See `SingletLaw.joint_readout`.

**Separated detectors.** A common corner receives both inputs. The four
preparations give a CHSH score of −2√2. By [`SingletLaw.separated_gap`](LeanBellDerivation.lean),
bounded local detector products with a common preparation average and no
remote setting in either detector's causal past must miss at least one of
these four correlations by **(√2 − 1)/2 ≈ 0.2071** or more. The intensity
calculation gives no rule for producing two separate binary outcomes.

### Does the shared χ field remember the interaction?

[`SharedMemory.recover_corner`](LeanBellDerivation/SharedMemory.lean) proves
that any later pair of consecutive **joint Ψ–χ states** determines the
original signed Ψ record and the original χ value at the corner. Reading
the two states in reverse order and applying the same update recovers the
earlier layers. A C19 neighborhood growing with elapsed time suffices.
This is an exact information result. It does not say that χ alone stores
the record, or that either local detector can recover it.

[`SharedMemory.after_corner`](LeanBellDerivation.lean) continues that same
free interaction without resetting either field. As an upper bound, both
meters may use the entire pre-choice pair as well as their own subsequent
local records. Even with that much information the score magnitude is at
most 2. The shared data are fixed before the two angles are chosen.
The more general `SharedMemory.angle_gap` also allows settings to affect
local fields, subject to the causal conditions below. Neither result
requires the outgoing fields to have split into identifiable particles.

### What if the angle selectors are made of the same fields?

[`InternalChoice.global_dependence`](LeanBellDerivation/SettingIndependence.lean)
proves that every deterministic setting event with probability strictly
between zero and one is dependent on the complete two-layer state of the
lattice. That state includes the devices that make the choices.

The source is a smaller part of the history. In
[`four_choices`](LeanBellDerivation/InternalChoice.lean) three copies of
the same interaction evolve freely in a single lattice. The source record
finishes on layer 3. Two local records finish on layer 4 at offsets −8
and +8. The central Ψ and χ trace stays fixed across all four setting
pairs. The existing zero/nonzero test labels the two settings per side.
These are examples of possible selector signals. The proof assumes no
physical model of a human or of how a dial is actuated.

[`distinction`](LeanBellDerivation/SettingIndependence.lean) compares
two ways of counting the very same eight histories.

| Quantity | Equal counts | Parity matches counted three times |
|---|---:|---:|
| Frequency of either source bit | 1/2 | 1/2 |
| Frequency of each pair of settings | 1/4 | 1/4 |
| Frequency of source bit 1 together with unequal setting bits | 1/4 | 3/8 |
| Is the pair independent of the source trace? | Yes | No |

The counts are explicit mathematical counterexamples. V3.7 supplies
the histories and does not prescribe either sampling rule. A common
distribution of the relevant source variables across setting pairs
requires a separate justification. This calculation predicts no new
Bell score.

### Counting repeated choices in one free history

[`TrialRates.lean`](LeanBellDerivation/TrialRates.lean) reads the same three
records in consecutive windows of one uninterrupted trajectory. Each window
counts once. The windows overlap and need no independence assumption.
The score requires observations of **all four** setting pairs.

* **Can both settings keep appearing?** The present selector tests exact
  zero versus nonzero. [`Repeated.lean`](LeanBellDerivation/Repeated.lean)
  proves that along a specific interpolation from any initial pair to a
  uniform pair, all but countably many interpolation parameters produce
  only the pair (true, true) forever. This includes arbitrarily small
  positive parameters. Such runs have no four-setting score. This is a
  sensitivity result along that line, with no probability distribution
  or finite-energy restriction on the infinite lattice.
* **What if all four occur?** Suppose each detector uses its own setting
  and the shared source bit, with any fixed response in [−1,1]. Reaching
  a score magnitude of 2√2 requires the frequency of source bit 1 to vary
  by at least √2 − 1 (41.42 percentage points) across the four setting pairs.
  This condition alone is insufficient.
* **Can the frequencies give the full singlet law?** No for those responses.
  If the absolute local means in each pair are at most δ, the score
  magnitude is at most 2 + 8δ. For binary ±1 readings, reaching 2√2 requires
  at least one detector in one pair to depart from 50/50 by at least
  (√2 − 1)/8, about 5.18 percentage points. Even if balance holds only
  in the limit, the score cannot converge to 2√2.

The last bound holds for any sequence of source and setting bits. It leaves
open richer shared Ψ–χ information, detector memory beyond those bits,
and the frequencies of specially prepared trajectories. No observed
frequency or new probability law was used.

## What cube spin gives the detectors

[SingletCoefficients](LeanBellDerivation/SingletCoefficients.lean) compares
the ordered local response at layers 2 and 3 with the anticommuting corner
operations. In the order ↑↑, ↑↓, ↓↑, ↓↓ the four records are
`128 h⁶ (0,1,−1,0)`. Dividing by their joint length gives
`(0,1/√2,−1/√2,0)` for every positive step. The opposite signs follow
from exchange. No product of two separate spin amplitudes reproduces
that table. For directions with dot product z, the four fractions of
total intensity are `(1−z,1+z,1+z,1−z)/4`.

Each entry comes from a different input preparation. A separated experiment
would have to produce these fractions as **joint counts** with one binary
answer on each side per trial. At 60° each side should split evenly, while
the two answers should disagree three times in four. Neither detector
needs the other detector's setting for this specification.

[FullRecord](LeanBellDerivation/FullRecord.lean) gives any fixed local
reader access to its setting and both fields at every layer of its region
through the read time. Each past may include the shared source and must
exclude the other selector's preparation region. This holds at the two
lab sites at offsets ±8 through layer 12. For the eight existing initial
preparations there are at most two distinct local histories at each fixed
setting. The score magnitude is bounded by 2 + 8δ for arbitrary counts
once all four pairs occur, where δ bounds each conditional mean in
absolute value. Exact 50/50 on each side in each pair gives at most 2.
Even asymptotic balance precludes convergence to 2√2 in this family.

[ContinuousRecord](LeanBellDerivation/ContinuousRecord.lean) allows a
single ongoing run to retain prior trials. Achieving 2√2 requires at
least one product average grouped by the actual settings to differ by
at least (√2−1)/2 from evaluating the same two reader arguments over
the entire sample. This is a comparison of recorded data. It does not
physically change a selector on a frozen history. For the existing
exact-zero settings on the tested initial-data line, at most countably
many parameter values can even cover all four pairs. The general
continuous case remains open.

### What survives separation

The two launch sites are in the z = 0 plane. With the original axial
background and no laboratories, reflecting the site address across that
plane preserves the full Ψ and χ history in a fixed component basis.
[Reflection](LeanBellDerivation/Reflection.lean) proves this by permuting
the C19 neighbors in both spatial terms. Equal histories can include zero.

[Side](LeanBellDerivation/Side.lean) computes a nontrivial example. On
layers 2 and 3, the ordered spin reading at (1,0,0) is 128 h⁶ det(u,v).
Both (1,0,1) and (1,0,−1) read 32 h⁶ det(u,v). The first leg has weight
one on the side and two at the center. The two-step weights sum to four
on the side and eight at the center. The quarter is an amplitude ratio.
The axial χ difference from leaving out the second input is proportional
to the overlap, with coefficient 32 h⁶ / 19 on the positive side. These
records form in parallel from the incoming fields.

[Outgoing](LeanBellDerivation/Outgoing.lean) places two laboratories on
opposite sides at z = ±D for any D ≥ 7. Their settings are read on
layers 3 and 4 using the existing local zero test. We vary the field
preparations in the laboratories and keep the source pair fixed in each
four-way comparison. The central three readings survive these changes.
Each meter may use its entire plane from layer 0 through D+4. Changing
the far setting cannot affect any of those local samples.

[Outgoing.joint_test](LeanBellDerivation.lean) proves on those same
histories that the original signed record remains recoverable from
later pairs of full lattice states. This inverse is unavailable to
the detectors. A different, two-site reconstruction on each detector
plane is proved below. With one common preparation
distribution and arbitrary bounded local outputs, |CHSH| ≤ 2.
The result includes balanced binary outputs.

[Ensembles](LeanBellDerivation/Ensembles.lean) also permits different
finite preparation distributions for each pair of settings. For each
preparation take its smallest fraction across the four distributions,
then sum these minima to obtain the common fraction C. We prove
|CHSH| ≤ 4 − 2C. Reaching 2√2 would require at least √2 − 1 (about
41.42%) outside that common fraction. This is a necessary condition
on the four distributions together. It is neither a pairwise distance
nor a prescription for generating data. No such frequencies are inserted.

### Can each side read the spin relationship?

**Yes for the existing extended detector planes.** For every D ≥ 7 and
positive timestep h, either plane z = ±D can reconstruct both launched
spinors using two Ψ samples from that plane alone. χ evolves throughout.
The reconstruction does not require the settings, the fields in the other
laboratory or a later snapshot of the lattice.

| Sampling site on either plane | First transverse reading at layer D+1 |
| --- | --- |
| (D+1, −1, ±D) | (2h²)ᴰ u |
| (−D−1, 0, ±D) | (2h²)ᴰ v |

[Front](LeanBellDerivation/Front.lean) derives the factor on the unique
extreme edge paths. [LocalFront](LeanBellDerivation/LocalFront.lean)
proves the local preparations leave those readings unchanged for both
settings. [Readback](LeanBellDerivation/Readback.lean) shows that through
layer D the whole plane is insensitive to the source spinors. At D+1
division by the known common factor recovers both inputs, hence the
central signed record and the χ difference from the single-input control.
Exchanging a spin and its partner reverses the recovered nonzero sign.
This is exact arithmetic. Small factors may amplify measurement errors.

**What a single site can know.** [Readback.timing](LeanBellDerivation.lean)
shows the samples arrive too soon to have passed through the completed
layer-3 interaction. They carry the inputs along two separate routes.
Combining these two readings at one site requires at least D+1 more
updates. Only three remain in this window. Recovering two arbitrary
unknown inputs at one site remains open. There is a different route
for a restricted family of preparations.

**One cube can distinguish preparations.** Fix the first spinor and a
finite list of possible second spinors. At each fixed positive step and
distance D ≥ 7, [SingleCube](LeanBellDerivation/SingleCube.lean) proves
that the station's own Ψ and χ through layer D are independent of the
source. The earlier binary reading records the dial. At D+1 the two
transverse Ψ entries at this one site distinguish every item on the
list for each setting pair and either side, outside finitely many common
laboratory scale factors. Compare preparations with settings held fixed.
This is injectivity in exact arithmetic, with no physical decoder or
noise tolerance proved. It does not certify a specific scale such as 1.

[Station](LeanBellDerivation/Station.lean) counts the weighted C19 paths
from the launches to the station. [StationLab](LeanBellDerivation/StationLab.lean)
uses the nonzero response with the labs switched off to prove a polynomial
in the lab scale is nonzero. The conclusion includes active labs. The
input distinction lets us infer the signed corner record on that family.
It does not show that the completed interaction travelled to the station.

**Does the cube select one outcome?** [StationOutputs](LeanBellDerivation/StationOutputs.lean)
proves that under the same conditions the cube distinguishes the parallel,
opposite and phase-reversed opposite controls while both complementary
amplitudes relative to the first input are nonzero for the up/down launch.
These are total local field readings, including the laboratory response.
[StationTurn](LeanBellDerivation/StationTurn.lean) also varies the second
spin at constant strength. Any continuous real reading of the site's
history that changes sign between the controls has an intermediate tie.
The intermediate value is a preparation angle, not a time between ticks.
Neither result derives an exclusive, persistent detector record.

[Readback.local_test](LeanBellDerivation.lean) lets each meter use the
reconstructed spin pair together with every other local reading. With
the same preparation distribution for all four settings, |CHSH| ≤ 2
even with that information. This includes the case of balanced binary
answers. No physical mechanism selecting the answers is assumed.

## Bell comparison

**The Bell–CHSH incompatibility is a mathematical result.**
[`FixedPair.bell`](LeanBellDerivation.lean) compares the spin weights
of one fixed corner record with every local product model satisfying
the assumptions below. The weights have CHSH score −2√2 at the stated
settings. Local models have absolute score at most 2. At least one
correlation must differ by (√2 − 1)/2 ≈ 0.2071 or more.

### Follow the proof

The precise conclusion is `FixedPair.result`. The four spin settings
are chosen before the native step or momenta. The source has two
transverse modes with unequal shell energies and centered initialization.
The four-component Dirac conditions hold at launch. Both fields then
follow the free V3.7 equations. `FixedPair.example_family` supplies
explicit momenta for every positive step.

The eight-corner record W uses Ψ at the origin on layers 1 and 2.
Its nonzero normalized coefficients T are fixed **once**, before
reading any setting. [BellTable.lean](LeanBellDerivation/BellTable.lean)
contracts T with two conjugated spin directions and squares the
magnitude, dividing only by the sizes of the basis vectors. This is
the joint spin readout used for the comparison. No event frequencies
are postulated or derived. For d = a·b the four weights are

| | b positive | b negative |
|---|---:|---:|
| a positive | (1 − d)/4 | (1 + d)/4 |
| a negative | (1 + d)/4 | (1 − d)/4 |

Lean proves nonnegativity, total 1, both marginal splits of 1/2 and
correlation −d. [BellCeiling.lean](LeanBellDerivation/BellCeiling.lean)
bounds the absolute score by 2√2 for **all** four directions in this
spin family. Perpendicular inputs and their bisectors attain the bound.
This is a sharp bound for this table family, with no claim about
arbitrary quantum operators.

The cube rotations fix the spin shape given the combined word.
The choice of that word and the squared joint projection are explicit
readout choices. V3.7 has not been shown to select them as the joint
statistics of two local outcomes. The audit excludes the older optical
and four-preparation score proofs from the new theorem's dependencies.

### What Lean checks

For a table E with two settings per side, use

    S(E) = E₀₀ + E₀₁ + E₁₀ − E₁₁.

| Stage | Proof | Result |
|---|---|---|
| 1 | [Local propagation](LeanBellDerivation/Cone.lean) | Agreement of both initial layers on the C19 paths to a detector forces agreement of its entire local history through layer n+1. |
| 2 | [Separation](LeanBellDerivation/CHSH.lean) | Changing the distant setting outside those paths leaves the local record unchanged. A separation of more than n cells on one axis suffices when settings change only their own regions. |
| 3 | [Correlations](LeanBellDerivation/CHSH.lean) | The product of two bounded records taken on the same trajectory gives `abs(S) ≤ 2` after any common finite weighted average. Constant positive records attain 2. |
| 4 | [Spin coefficients](LeanBellDerivation/WordUniqueness.lean) and [weights](LeanBellDerivation/BellTable.lean) | The same nonzero word gives all settings and both balanced marginals. |
| 5 | [Sharp spin bound](LeanBellDerivation/BellCeiling.lean) and [separation](LeanBellDerivation.lean) | The attainable magnitude 2√2 exceeds the local bound. The same table enters the quantitative gap theorem. |

### What goes into the bound

* V3.7 supplies the deterministic update for both complex triples. The proof imports its first variation and unique step through the pinned Born library. The infinite lattice has no finite boundary. A tick reads the current C19 neighborhood and the preceding local layer. The field equations are unchanged.
* For each shared preparation, four possible experiments start from two-layer data. Each remote choice leaves both initial fields unchanged throughout the other detector's causal past. The two pasts may overlap. The shared source and initial detector memories may be correlated. This separation of the settings is an experimental assumption. Equality of the resulting local histories is a theorem.
* A meter takes its own setting and every local sample through the deadline. Its real output lies in [−1,1]. Binary signs are included. A tie may count as zero. No trial is discarded or renormalized according to the selected settings.
* The same averaging rule applies to all four choices. `native_bound` uses arbitrary nonnegative weights totaling one. `common_bound` permits any index type and any common constant-preserving, additive, monotone average on bounded real functions. These assumptions encode a common ensemble. The equations alone do not generate a sampling law. An individual finite estimate from four independently sampled subsets need not satisfy the population bound exactly.

### Separate control with one optical analyzer

For each analyzer, the existing Born construction prepares phase references and measures face intensities after one update. The normalized difference is the dot product of the input and analyzer axes. Lean constructs two inputs and two fixed reference fields that work for **every positive time step**. This gives the table

| Preparation | (x+y)/√2 | (x−y)/√2 |
|---|---:|---:|
| x | 1/√2 | 1/√2 |
| y | 1/√2 | −1/√2 |

The analyzer receives the chosen input. The first setting therefore lies in the readout's causal past. No entangled state, joint probabilities, event selection, or experimentally observed Bell violation follows from this table. For the two-party benchmark see [IBM Quantum's CHSH experiment](https://quantum.cloud.ibm.com/docs/en/tutorials/chsh-inequality).

## Reproduction

Use Lean 4.37.0 and Python 3. With Git dependencies available, run this command from the repository root.

```sh
python -X utf8 verify.py
```

The verifier builds both derivations, checks the eight accepted Pauli exclusion
statements and traces the dependencies of the Bell and exclusion theorems.
It checks every module for axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. The build uses the pinned libraries directly and requires no
LeanPool checkout, simulations or fitted parameters.

In a registered C19Workspace checkout run `python -X utf8 c19.py verify LeanBellDerivation`.

See [stages and scope](STAGES.md) for exact revisions and the limits of the conclusion.

## Research paper

[Ordered exclusion records and Bell bounds from cubical spin readouts](paper/C19_Bell_Exclusion.pdf) ([editable LaTeX source](paper/C19_Bell_Exclusion.tex)). The manuscript is licensed under CC BY-NC-ND 4.0; the Lean software retains its existing license.

Published manuscript and citation: [DOI 10.5281/zenodo.25642141](https://doi.org/10.5281/zenodo.25642141).

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)


### Independent exterior-algebra comparison

`LeanBellDerivation/Exclusion/TauCetiBridge.lean` compares the existing native
same-copy positive-shell pair operator and ordered live record with Tau Ceti's
actual exterior product of both full eight-corner words, at the pinned
revision `8da081f38942c3b2b4930ac863f772106d6ef9d8`. The independent Gram
determinant vanishes exactly when the native pair operator does; a nonzero
opposite-spin preparation gives a positive Gram pairing and nonzero native
ordered record at positive step size. This is not an occupation theorem or
physical detector claim. The signed record retains its original native scale;
the independent Gram pairing does not encode the signed ordering.
