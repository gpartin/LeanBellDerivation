import LeanBellDerivation.MathlibJointBridge
import LeanBellDerivation.MathlibCHSHBridge
import LeanBellDerivation.Contrast
import LeanBellDerivation.Exclusion.Pairs
import LeanBellDerivation.Exclusion.TauCetiBridge
import LeanBellDerivation.SingletLaw
import LeanBellDerivation.SharedMemory
import LeanBellDerivation.SettingIndependence
import LeanBellDerivation.TrialRates
import LeanBellDerivation.ContinuousRecord
import LeanBellDerivation.SingletCoefficients
import LeanBellDerivation.Ensembles
import LeanBellDerivation.Readback
import LeanBellDerivation.StationOutputs
import LeanBellDerivation.PacketPair
import LeanBellDerivation.SingleSinglet
import LeanBellDerivation.SingletOrigin
import LeanBellDerivation.WordUniqueness
import LeanBellDerivation.BellCeiling

/-! The optical comparison and the Bell obstruction on the same V3.7 equations.
Only the latter uses two local records in each trial. -/
noncomputable section
namespace C19Bell
open LeanEinstein.Stage1 C19Born C19Born.Angles
open LeanDirac (UniformCell2)

variable {n : ℕ} {A B : Set Site}

/-- The upper bound is sharp, even with identical settings-independent records.
This is a control on the bound and makes no claim about a spin detector. -/
theorem sharp (n : ℕ) (A B : Set Site) (h : ℝ) (p q : C19Born.Field) :
    ∃ (t : Trial n A B) (L : Meter n A) (R : Meter n B),
      (∀ a b, FreelyEvolves h (t.history h a b)) ∧ score (product h t L R) = 2 := by
  let t : Trial n A B := ⟨fun _ _ => p, fun _ _ => q,
    fun _ _ _ _ _ _ => ⟨rfl,rfl⟩, fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩
  refine ⟨t, fun _ _ => ⟨1, by norm_num⟩, fun _ _ => ⟨1, by norm_num⟩, t.free_history h, ?_⟩
  norm_num [score, product]

/-- A common expectation need only be linear on bounded readings, positive
and normalized. It need not sample finitely many configurations. -/
structure Average (Ω : Type) where
  eval : (Ω → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, (∃ M, ∀ i, |f i| ≤ M) → (∃ M, ∀ i, |g i| ≤ M) →
    eval (fun i => f i + g i) = eval f + eval g
  mono : ∀ f g, (∃ M, ∀ i, |f i| ≤ M) → (∃ M, ∀ i, |g i| ≤ M) →
    (∀ i, f i ≤ g i) → eval f ≤ eval g

variable {Ω : Type}

/-- Every finite preparation with normalized nonnegative weights is admissible. -/
def weighted [Fintype Ω] (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) :
    Average Ω where
  eval f := ∑ i, w i * f i
  const c := by rw [← Finset.sum_mul, one, one_mul]
  add f g _ _ := by simp only [mul_add, Finset.sum_add_distrib]
  mono f g _ _ le := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)

private theorem sum_bounded (f g : Ω → ℝ)
    (hf : ∃ M, ∀ i, |f i| ≤ M) (hg : ∃ M, ∀ i, |g i| ≤ M) :
    ∃ M, ∀ i, |f i + g i| ≤ M := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

/-- One expectation applies even when shared initial data have arbitrarily
many possible values. Add the fourth term back to avoid any signed weights. -/
theorem memory_bound (h : ℝ) (t : Ω → Trial n A B)
    (L : Ω → Meter n A) (R : Ω → Meter n B)
    (μ : Average Ω) :
    |score (fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b))| ≤ 2 := by
  let f := fun a b (i : Ω) => product h (t i) (L i) (R i) a b
  let s := fun i => score (product h (t i) (L i) (R i))
  have hb (a b) : ∃ M, ∀ i, |f a b i| ≤ M := by
    refine ⟨1, fun i => ?_⟩
    let u := (t i).history h a b
    change |(L i a (traceAt n A u)).val * (R i b (traceAt n B u)).val| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (L i a (traceAt n A u)).property).trans
      (R i b (traceAt n B u)).property
  have per_trial (i : Ω) : |s i| ≤ 2 := trial_bound h (t i) (L i) (R i)
  have hs : ∃ M, ∀ i, |s i| ≤ M := ⟨2, per_trial⟩
  have hc (c : ℝ) : ∃ M, ∀ _ : Ω, |c| ≤ M := ⟨|c|, fun _ => le_rfl⟩
  have bound : |μ.eval s| ≤ 2 := by
    apply abs_le.mpr
    constructor
    · rw [← μ.const (-2)]
      exact μ.mono _ _ (hc _) hs fun i => (abs_le.mp (per_trial i)).1
    · rw [← μ.const 2]
      exact μ.mono _ _ hs (hc _) fun i => (abs_le.mp (per_trial i)).2
  have e : (fun i => s i + f true true i) =
      fun i => f false false i + f false true i + f true false i := by
    funext i
    simp only [s, f, score, sub_add_cancel]
  have he := congrArg μ.eval e
  rw [μ.add _ _ hs (hb true true),
      μ.add _ _ (sum_bounded _ _ (hb false false) (hb false true)) (hb true false),
      μ.add _ _ (hb false false) (hb false true)] at he
  change |μ.eval (f false false) + μ.eval (f false true) + μ.eval (f true false) -
    μ.eval (f true true)| ≤ 2
  rw [← he, add_sub_cancel_right]
  exact bound

/-- The original bound for fixed meters. -/
theorem common_bound (h : ℝ) (t : Ω → Trial n A B) (L : Meter n A) (R : Meter n B)
    (μ : Average Ω) :
    |score (fun a b => μ.eval (fun i => product h (t i) L R a b))| ≤ 2 :=
  memory_bound h t (fun _ => L) (fun _ => R) μ

/-- Keep the input and reference choices fixed as the step changes. -/
theorem optical_score :
    ∃ (v : Bool → UniformCell2) (p : Bool → C19Born.Field),
    ∀ h : ℝ, 0 < h →
      (∀ a b, FreelyEvolves h (run h (p b) (Optics.pulse (v a)))) ∧
      score (contrast h v p) = 2 * Real.sqrt 2 := by
  apply face_table.imp
  intro v hp
  apply hp.imp
  intro p data h hh
  have t := data.2 h hh
  exact ⟨fun a b => (t a b).1, contrast_score (C := contrast h v p) (fun a b => (t a b).2)⟩

/-- A shared preparation cannot reproduce all four single-system readings. -/
theorem comparison (h : ℝ) (hh : 0 < h) (μ : Average Ω)
    (t : Ω → Trial n A B) (L : Meter n A) (R : Meter n B) :
    let E := fun a b => μ.eval (fun i => product h (t i) L R a b)
    |score E| ≤ 2 ∧ |score E| < 2 * Real.sqrt 2 ∧
    ∃ (v : Bool → UniformCell2) (p : Bool → C19Born.Field),
      (∀ a b, FreelyEvolves h (run h (p b) (Optics.pulse (v a)))) ∧
      score (contrast h v p) = 2 * Real.sqrt 2 ∧
      ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |contrast h v p a b - E a b| := by
  intro E
  have bound : |score E| ≤ 2 := common_bound h t L R μ
  refine ⟨bound, bound.trans_lt above_two, ?_⟩
  apply optical_score.imp
  intro v hp
  apply hp.imp
  intro p data
  have e := data h hh
  exact ⟨e.1, e.2, mismatch (contrast h v p) E e.2 bound⟩

namespace SingletLaw

/-- Fix both pairs of spinors before choosing the step, the separated
detectors, their histories or their common preparation average. At least
one of the four settings must miss the shared-corner contrast. -/
theorem separated_gap :
    ∃ u v : Bool → UniformCell2,
      (∀ a, u a ≠ 0 ∧ axis (u a) = inputAxis a) ∧
      (∀ b, v b ≠ 0 ∧ axis (v b) = analyzerAxis b) ∧
      ∀ h : ℝ, 0 < h → (∀ a b, runs h (u a) (v b)) ∧
        score (table h u v) = -(2 * Real.sqrt 2) ∧
        ∀ {Ω : Type} {n : ℕ} {A B : Set Site} (t : Ω → Trial n A B)
          (L : Meter n A) (R : Meter n B) (μ : Average Ω),
          ∃ a b, (Real.sqrt 2 - 1)/2 ≤
            |table h u v a b - μ.eval (fun i => product h (t i) L R a b)| := by
  obtain ⟨u,v,hu,hv,data⟩ := table_witness
  refine ⟨u,v,hu,hv,?_⟩
  intro h hh
  obtain ⟨live,sc⟩ := data h hh
  refine ⟨live,sc,?_⟩
  intro Ω n A B t L R μ
  let E := fun a b => μ.eval (fun i => product h (t i) L R a b)
  have bound : |score E| ≤ 2 := common_bound h t L R μ
  obtain ⟨a,b,gap⟩ := mismatch (fun a b => -table h u v a b) (fun a b => -E a b)
    (by rw [score_neg, sc, neg_neg]) (by rw [score_neg, abs_neg]; exact bound)
  rw [show -table h u v a b - -E a b = -(table h u v a b - E a b) by ring,
    abs_neg] at gap
  exact ⟨a,b,gap⟩

end SingletLaw

namespace SharedMemory
open C19Pauli
open SharedCorner (flow)

/-- Each meter may use the entire setting-independent memory, its own
direction, and every local Ψ and χ reading. No restriction to linear meters. -/
abbrev Reader (M : Type) (n : ℕ) (zone : Set Site) :=
  M → Direction → Trace n zone → {r : ℝ // |r| ≤ 1}

variable {M : Type}

/-- The product is formed within each trial before the common average. -/
def observed (h : ℝ) (t : Ω → Trial n A B) (m : Ω → M)
    (L : Reader M n A) (R : Reader M n B) (μ : Average Ω) (a b : Bool) :=
  μ.eval (fun i => product h (t i) (fun x => L (m i) (inputAxis x))
    (fun y => R (m i) (analyzerAxis y)) a b)

/-- Even perfect shared memory, including both fields throughout the common
past, cannot supply the opposite detector's independent late choice. -/
theorem angle_gap (h : ℝ) (t : Ω → Trial n A B) (m : Ω → M)
    (L : Reader M n A) (R : Reader M n B) (μ : Average Ω) :
    let E := observed h t m L R μ
    |score E| ≤ 2 ∧
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤
      |-(inputAxis a).dot (analyzerAxis b) - E a b| := by
  intro E
  have bound : |score E| ≤ 2 := memory_bound h t
    (fun i x => L (m i) (inputAxis x)) (fun i y => R (m i) (analyzerAxis y)) μ
  refine ⟨bound, ?_⟩
  obtain ⟨a,b,e⟩ := mismatch (fun a b => (inputAxis a).dot (analyzerAxis b))
    (fun a b => -E a b) (contrast_score (fun _ _ => rfl))
    (by rw [SingletLaw.score_neg, abs_neg]; exact bound)
  refine ⟨a,b,?_⟩
  rw [show -(inputAxis a).dot (analyzerAxis b) - E a b =
    -((inputAxis a).dot (analyzerAxis b) - -E a b) by ring, abs_neg]
  exact e

/-- Fix a common corner interaction, let it evolve for any further k
steps, and use the very same history in each detector. The original
record remains recoverable even as the four-setting law fails. -/
theorem after_corner (h : ℝ) (k : ℕ) (u v : Ω → UniformCell2)
    (L : Reader Snapshot n A) (R : Reader Snapshot n B) (μ : Average Ω) :
    let f := fun i => flow h (u i) (v i)
    let m := fun i => snapshot (f i) k
    let t : Ω → Trial n A B := fun i => onward (f i) k
    let E := observed h t m L R μ
    (∀ i, recover h k (m i) =
      (128*(h:ℂ)^6 * Exchange.det (u i) (v i), (f i 3).chi (Optics.tip 0))) ∧
    (∀ i a b, (t i).history h a b = fun j => f i (2+k+j)) ∧
    |score E| ≤ 2 ∧
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤
      |-(inputAxis a).dot (analyzerAxis b) - E a b| := by
  intro f m t E
  exact ⟨fun i => recover_corner h (u i) (v i) k,
    fun i a b => same_history (SharedCorner.live h (u i) (v i)) k a b,
    angle_gap h t m L R μ⟩

end SharedMemory

namespace Outgoing
open C19Born SharedMemory
open C19Born.Optics (tip)

/-- The same evolving histories have an exchange-sensitive record in
three places, local physical dials and a causal bound on all four
correlations. The reconstruction from a later global snapshot is a
proof of persistence only. No meter receives that snapshot. -/
theorem joint_test {h : ℝ} {D : ℕ} (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : Ω → UniformCell2) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (L : Ω → Meter (D+3) (sheet (-(D:ℤ)))) (R : Ω → Meter (D+3) (sheet D))
    (μ : Average Ω) :
    let f := fun i => (experiment h D (u i) (v i) (l i) (r i)).history h
    let E := fun a b => μ.eval (fun i => actual h D (u i) (v i) (l i) (r i) (L i) (R i) a b)
    (∀ i a b, FreelyEvolves h (f i a b) ∧ settings D (f i a b) = (a,b) ∧
      4 * stamp (f i a b) (tip 13) = stamp (f i a b) (tip 0) ∧
      4 * stamp (f i a b) (tip 12) = stamp (f i a b) (tip 0) ∧
      ∀ k, (recover h k (snapshot (f i a b) k)).1 =
        128*(h:ℂ)^6 * Exchange.det (u i) (v i)) ∧
    |score E| ≤ 2 ∧ |score E| < 2 * Real.sqrt 2 := by
  intro f E
  let t := fun i => experiment h D (u i) (v i) (l i) (r i)
  have limit : |score E| ≤ 2 := by
    have eq : E = fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b) := by
      funext a b
      apply congrArg μ.eval
      funext i
      dsimp only [actual]
      rw [physical_dials hh far (hl i) (hr i)]
      rfl
    rw [eq]
    exact memory_bound h t L R μ
  refine ⟨?_,limit,limit.trans_lt above_two⟩
  intro i a b
  have live : FreelyEvolves h (f i a b) := (t i).free_history h a b
  obtain ⟨eq,s1,s2⟩ := three_records h D (u i) (v i) (l i) (r i) a b
  refine ⟨live, physical_dials hh far (hl i) (hr i) _ _ _ _,s1,s2,?_⟩
  intro k
  obtain ⟨p,q⟩ := reverse_run live 2 k
  unfold recover snapshot
  dsimp only
  rw [q,p]
  exact eq

end Outgoing

namespace Readback
open Outgoing (sheet actual experiment stamp)
open Front (height ray scene)
open C19Born.Optics (tip)

/-- Both readings are produced too early to be relays from the completed
central record on layer 3. Nor can one site gather those samples within
the three remaining updates of the comparison. -/
theorem timing {D : ℕ} (far : 7 ≤ D) (s : Bool) :
    (∀ t, ¬ Past (D-2) (ray t s D) (tip 0)) ∧
    (∀ x k, Past k x (ray true s D) → Past k x (ray false s D) → D+1 ≤ k) ∧
    (¬ ∃ x, Past 3 x (ray true s D) ∧ Past 3 x (ray false s D)) := by
  have need (x : Site) (k : ℕ) (l : Past k x (ray true s D))
      (r : Past k x (ray false s D)) : D+1 ≤ k := by
    have p := (axis_bound l 0).2
    have q := (axis_bound r 0).1
    simp [ray,height] at p q
    omega
  refine ⟨?_,need,?_⟩
  · intro t p
    have e := axis_bound p 2
    change height s D - ((D-2 : ℕ):ℤ) ≤ 0 ∧ 0 ≤ height s D + ((D-2 : ℕ):ℤ) at e
    cases s <;> simp [height] at e <;> omega
  · rintro ⟨x,p,q⟩
    have := need x 3 p q
    omega

/-- An observer may use the reconstructed spin pair and every remaining
sample from that observer's own plane. No source data are passed in. -/
abbrev Processor (D : ℕ) (s : Bool) :=
  Bool → UniformCell2 × UniformCell2 → Trace (D+3) (sheet (height s D)) →
    {x : ℝ // |x| ≤ 1}

def meter {D : ℕ} (h : ℝ) (s : Bool) (P : Processor D s) :
    Meter (D+3) (sheet (height s D)) :=
  fun setting data => P setting (pair h s data) data

private theorem local_fact {h : ℝ} {D : ℕ} (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : UniformCell2) (a b s : Bool) :
    let f := scene h D u v l r a b
    pair h s (localData D s f) = (u,v) ∧
    (record h s (localData D s f)).1 = stamp f (tip 0) := by
  intro f
  refine ⟨received hh far u v l r a b s,?_⟩
  unfold f
  rw [recover hh far u v l r a b s]

theorem local_test {h : ℝ} {D : ℕ} (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : Ω → UniformCell2) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (L : Processor D false) (R : Processor D true) (μ : Average Ω) :
    let f := fun i a b => scene h D (u i) (v i) (l i) (r i) a b
    let E := fun a b => μ.eval (fun i => actual h D (u i) (v i) (l i) (r i)
      (meter h false L) (meter h true R) a b)
    (∀ i a b, FreelyEvolves h (f i a b) ∧ Outgoing.settings D (f i a b) = (a,b) ∧
      ∀ s, pair h s (localData D s (f i a b)) = (u i,v i) ∧
        (record h s (localData D s (f i a b))).1 = stamp (f i a b) (tip 0)) ∧
    |score E| ≤ 2 ∧ |score E| < 2 * Real.sqrt 2 := by
  intro f E
  obtain ⟨run,limit⟩ := Outgoing.joint_test hh far u v l r hl hr
    (fun _ => meter h false L) (fun _ => meter h true R) μ
  refine ⟨?_,limit⟩
  intro i a b
  refine ⟨(run i a b).1,(run i a b).2.1,?_⟩
  intro s
  exact local_fact hh far (u i) (v i) (l i) (r i) a b s

end Readback

namespace PacketPair
open C19Born C19Pauli SharedMemory

/-- Packet control. Both complete input spectra, one centered native
launch, arbitrary free waiting time and the same history for both readers.
The average and the causal restrictions are those of angle_gap. -/
theorem separated {L : ℕ} [NeZero L] {h : ℝ} (hh : 0 < h)
    (q r : Ω → Data L) (wait : ℕ)
    (left : Reader Snapshot n A) (right : Reader Snapshot n B) (μ : Average Ω) :
    let f := fun i => history h (q i) (r i)
    let m := fun i => snapshot (f i) wait
    let t : Ω → Trial n A B := fun i => onward (f i) wait
    let E := observed h t m left right μ
    (∀ i c, ∀ w ∈ ({q i,r i} : Set (Data L)),
      ∀ j, SpinDimension.shell8 (LeanDirac.periodicQuantizedMomentum L j)
        (embed c (modes w j))) ∧
    (∀ i x, Crossing.velocity h (f i) x = speed (q i + r i) x) ∧
    (∀ i a b, (t i).history h a b = fun j => f i (2+wait+j)) ∧
    |score E| ≤ 2 ∧
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤
      |-(inputAxis a).dot (analyzerAxis b) - E a b| := by
  intro f m t E
  exact ⟨fun _ c w _ j => ((complete w c).2 j).2.2,
    fun i x => ((release hh (q i) (r i)).2.2 x).1,
    fun i a b => same_history (release hh (q i) (r i)).1 wait a b,
    angle_gap h t m left right μ⟩

end PacketPair

namespace FixedPair
open LeanDirac (LatticeMomentum CubicalCell8)
open C19Heisenberg SpinDimension
open OneWord (entry unit expand)
open SpinTest (partner)

/-- A Bell comparison against all bounded local histories, including
trial-dependent meters. The preparation average is common to the four
settings. No identifications of joint weights with local events. -/
def separatedLimit (h : ℝ) (Q : Bool → Bool → ℝ) : Prop :=
  ∀ {ι : Type} {m : ℕ} {X Y : Set Site} (t : ι → Trial m X Y)
    (L : ι → Meter m X) (R : ι → Meter m Y) (μ : Average ι),
    let E := fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b)
    |score E| ≤ 2 ∧ |score E| < |score Q| ∧
      ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |Q a b - E a b|

theorem gap {Q : Bool → Bool → ℝ} (q : score Q = -(2 * Real.sqrt 2)) (h : ℝ) :
    separatedLimit h Q := by
  intro ι m X Y t L R μ E
  have b : |score E| ≤ 2 := memory_bound h t L R μ
  have e : |score Q| = 2 * Real.sqrt 2 := by
    rw [q,abs_neg,abs_of_nonneg (by positivity)]
  refine ⟨b,e.symm ▸ b.trans_lt above_two,?_⟩
  obtain ⟨i,j,p⟩ := mismatch (fun a b => -Q a b) (fun a b => -E a b)
    (by rw [SingletLaw.score_neg,q,neg_neg])
    (by rw [SingletLaw.score_neg,abs_neg]; exact b)
  rw [show -Q i j - -E i j = -(Q i j - E i j) by ring,abs_neg] at p
  exact ⟨i,j,p⟩

/-- One freely evolved history supplies every spin weight. The spin
shell statements apply to the launch. Projection and squared norm
are the mathematical readout, not additional evolution equations. -/
def result (h : ℝ) (k l : LatticeMomentum) (w : CubicalCell8)
    (u v : Bool → UniformCell2) : Prop :=
  let f := Unequal.path h k l 1 1
  let W := OneWord.localWord (f 1) (f 2) 0 w
  let T := unit W
  let Q := table T u v
  FreelyEvolves h f ∧
  (∀ s copy, let m := if s then k else l
             let z := LeanDirac.canonicalSpectralMomentumReadout LeanDirac.chi0
               (shellEnergy m) m (Crossing.channel h f s)
             shell4 m z ∧ C19Pauli.embed copy z ≠ 0 ∧ shell8 m (C19Pauli.embed copy z)) ∧
  W 6 ≠ 0 ∧ CommonTurn.compatible entry ∧ Origin.singlet (entry W) ∧
  (∀ R, CommonTurn.compatible R → R W = 0 ∨ Origin.singlet (R W)) ∧
  (∀ c d x y, expand c d k l T ≠ Whole.product x y) ∧
  (∀ x y : UniformCell2, x ≠ 0 → y ≠ 0 →
    let a := weight T x y
    let b := weight T x (partner y)
    let c := weight T (partner x) y
    let d := weight T (partner x) (partner y)
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b+c+d = 1 ∧ a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = 1/2 ∧ b+d = 1/2 ∧
    corr T x y = -((axis x).dot (axis y))) ∧
  (∀ p q : Bool → UniformCell2, (∀ i, p i ≠ 0) → (∀ j, q j ≠ 0) →
    |score (table T p q)| ≤ 2 * Real.sqrt 2) ∧
  score Q = -(2 * Real.sqrt 2) ∧ separatedLimit h Q

/-- The two setting pairs are fixed before the source and step are
chosen. In particular no setting changes the native input history. -/
theorem bell :
    ∃ u v : Bool → UniformCell2,
      (∀ i, u i ≠ 0 ∧ axis (u i) = inputAxis i) ∧
      (∀ j, v j ≠ 0 ∧ axis (v j) = analyzerAxis j) ∧
      ∀ {h : ℝ}, 0 < h → ∀ {k l : LatticeMomentum}, shellEnergy k ≠ shellEnergy l →
      ∀ w : CubicalCell8, w 0 = 1 → result h k l w u v := by
  obtain ⟨u,v,hu,hv,attain⟩ := optimal
  refine ⟨u,v,hu,hv,?_⟩
  intro h hh k l ne w hw
  obtain ⟨live,ok,sig,all⟩ := CommonTurn.native_word hh ne w hw
  have nz := (Origin.after_iff _).mp sig
  have sc := attain _ nz
  exact ⟨live,(OneWord.one_history hh ne false false w hw).2.1,nz,ok,sig,
    fun R hr => all R hr 1 2 0,fun c d => OneWord.nonproduct _ nz c d k l,
    fun _ _ hx hy => law nz hx hy,fun _ _ a b => ceiling nz a b,sc,gap sc h⟩

/-- Nonvacuity for an explicit family of sources and every positive step. -/
theorem example_family :
    ∃ u v : Bool → UniformCell2, ∀ h t : ℝ, 0 < h → 0 < t →
      result h ![t,0,0] ![-2*t,0,0] (fun _ => 1) u v := by
  obtain ⟨u,v,_,_,go⟩ := bell
  exact ⟨u,v,fun _ t hh ht => go hh (OneWord.example_pair t ht) _ rfl⟩

end FixedPair

end C19Bell
