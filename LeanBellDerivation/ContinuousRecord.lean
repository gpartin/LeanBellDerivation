import LeanBellDerivation.FullRecord

/-! One uninterrupted run. A local meter sees both fields from layer
zero through the chosen read time, including every earlier trial. -/
noncomputable section
namespace C19Bell.FullRecord
open Repeated InternalChoice C19Born LeanEinstein.Stage1
open Filter Topology

/-- The setting at j uses layers j+3 and j+4. Allow d further updates.
Past values remain available even when windows overlap. -/
abbrev Recorder (d : ℕ) (A : Set Site) := (j : ℕ) → Meter (j+3+d) A

variable {A B : Set Site} {d e : ℕ}

def readL (L : Recorder d A) (f : History) (j : ℕ) :=
  (L j (settings (later f j)).1 (traceAt (j+3+d) A f)).val

def readR (R : Recorder e B) (f : History) (j : ℕ) :=
  (R j (settings (later f j)).2 (traceAt (j+3+e) B f)).val

/-- The dial itself is computed inside the lab. If the preparations match
throughout its past, no deterministic memory function can tell them apart. -/
theorem prefix_local {h : ℝ} {f g : History} (hf : FreelyEvolves h f)
    (hg : FreelyEvolves h g) (L : Recorder d A) (R : Recorder e B) (j : ℕ)
    (la : atLab (-8) ∈ A) (rb : atLab 8 ∈ B) :
    ((∀ x ∈ A, Initial (j+3+d) x f g) → readL L f j = readL L g j) ∧
    ((∀ x ∈ B, Initial (j+3+e) x f g) → readR R f j = readR R g j) := by
  have dial {Z : Set Site} {x : Site} {k : ℕ}
      (hx : x ∈ Z) (t : traceAt (j+3+k) Z f = traceAt (j+3+k) Z g) :
      view (later f j) x 1 = view (later g j) x 1 := by
    funext i
    exact congrFun (congrFun t ⟨x,hx⟩) ⟨j+(1+i.val), by omega⟩
  constructor
  · intro init
    have t := trace_eq hf hg init
    simp only [readL, settings, t, dial la t]
  · intro init
    have t := trace_eq hf hg init
    simp only [readR, settings, t, dial rb t]

/-- Balanced actual means force a nonzero joint departure from any
reference pair if the observed score reaches the target. -/
theorem required_change (f : History) (L : Recorder d A) (R : Recorder e B)
    (N : ℕ) (ok : Covered f N) (l r : Bool → Reading) :
    let G := visits f N
    let X := readL L f
    let Y := readR R f
    (∀ a b, mean G X a b = 0) → (∀ a b, mean G Y a b = 0) →
    2 * Real.sqrt 2 ≤ |score (joint G X Y)| →
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |residual G X Y l r a b| := by
  intro G X Y left right target
  by_contra! small
  have each (a b) : joint G X Y a b + (l a).val * (r b).val =
      residual G X Y l r a b := by
    rw [identity G ok,left,right]
    ring
  have c := four_numbers (l false).property (l true).property (r false).property (r true).property
  have entry (a b) := abs_lt.mp ((each a b).symm ▸ small a b :
    |joint G X Y a b + (l a).val * (r b).val| < (Real.sqrt 2 - 1)/2)
  have ff := entry false false
  have ft := entry false true
  have tf := entry true false
  have tt := entry true true
  have cb := abs_le.mp c
  unfold score at target
  rcases le_abs.mp target with le | le <;> linarith

/-- No open interval along this initial-state path supports a full
four-pair score, even allowing a different entire reader at each point. -/
def succeeds (f : History) (L : Recorder d A) (R : Recorder e B) : Prop :=
  (∀ᶠ N in atTop, Covered f N) ∧
  (∀ a b, Tendsto (fun N => mean (visits f N) (readL L f) a b) atTop (𝓝 0)) ∧
  (∀ a b, Tendsto (fun N => mean (visits f N) (readR R f) a b) atTop (𝓝 0)) ∧
  Tendsto (fun N => |score (joint (visits f N) (readL L f) (readR R f))|)
    atTop (𝓝 (2 * Real.sqrt 2))

theorem exceptional_success (h : ℝ) (p q : C19Born.Field) :
    Set.Countable {t : ℝ | ∃ (d e : ℕ) (A B : Set Site)
      (L : Recorder d A) (R : Recorder e B), succeeds (path h p q t) L R} := by
  apply (exceptional_coverage h p q).mono
  rintro t ⟨d,e,A,B,L,R,ok⟩
  exact ok.1.exists

theorem unstable_success (h : ℝ) (p q : C19Born.Field) {ε : ℝ} (pos : 0 < ε) :
    path h p q 0 = run h p q ∧
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ FreelyEvolves h (path h p q t) ∧
      ∀ {d e : ℕ} {A B : Set Site} (L : Recorder d A) (R : Recorder e B),
        ¬ succeeds (path h p q t) L R := by
  obtain ⟨orig,t,lo,hi,live,fail⟩ := no_open_selection h p q pos
  refine ⟨orig,t,lo,hi,live,?_⟩
  intro d e A B L R ok
  obtain ⟨N,cov⟩ := ok.1.exists
  exact fail N cov

/-- A comparison only. Keep both complete transcripts from trial j and
apply each local meter at the indicated argument. The real observations
use the actual dial arguments. No changed history is evolved. -/
def replay (f : History) (L : Recorder d A) (R : Recorder e B) (j : ℕ) (a b : Bool) :=
  (L j a (traceAt (j+3+d) A f)).val * (R j b (traceAt (j+3+e) B f)).val

def pooled (f : History) (L : Recorder d A) (R : Recorder e B) (N : ℕ) (a b : Bool) :=
  (∑ j ∈ Finset.range N, replay f L R j a b) / (N:ℝ)

theorem observed_replay (f : History) (L : Recorder d A) (R : Recorder e B)
    (N : ℕ) (a b : Bool) :
    joint (visits f N) (readL L f) (readR R f) a b =
      mean (visits f N) (fun j => replay f L R j a b) a b := by
  unfold joint mean
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have eq : settings (later f j) = (a,b) := (Finset.mem_filter.mp hj).2
  simp only [readL,readR,replay,eq]

theorem pooled_bound (f : History) (L : Recorder d A) (R : Recorder e B)
    (N : ℕ) (pos : 0 < N) : |score (pooled f L R N)| ≤ 2 := by
  have each (j : ℕ) : |score (replay f L R j)| ≤ 2 := by
    let x := fun a => L j a (traceAt (j+3+d) A f)
    let y := fun b => R j b (traceAt (j+3+e) B f)
    exact four_numbers (x false).property (x true).property
      (y false).property (y true).property
  have eq : score (pooled f L R N) =
      (∑ j ∈ Finset.range N, score (replay f L R j)) / (N:ℝ) := by
    simp only [pooled,score,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      sub_div,add_div]
  have pn : 0 < (N:ℝ) := by exact_mod_cast pos
  rw [eq,abs_div,abs_of_pos pn,div_le_iff₀ pn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b := Finset.sum_le_sum (s := Finset.range N) (fun j _ => each j)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using b

/-- A score of the target magnitude on endogenous settings requires a
difference between conditional and common-history product averages. This
does not assert that physical dials can be changed on a frozen trace. -/
theorem sampling_gap (f : History) (L : Recorder d A) (R : Recorder e B)
    (N : ℕ) (ok : Covered f N)
    (target : 2 * Real.sqrt 2 ≤ |score (joint (visits f N) (readL L f) (readR R f))|) :
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤
      |mean (visits f N) (fun j => replay f L R j a b) a b - pooled f L R N a b| := by
  obtain ⟨j,hj⟩ := ok false false
  have pos : 0 < N :=
    Nat.zero_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have common := abs_le.mp (pooled_bound f L R N pos)
  by_contra! small
  have gap (a b) := abs_lt.mp (small a b)
  have ff := gap false false
  have ft := gap false true
  have tf := gap true false
  have tt := gap true true
  unfold score at common target
  simp only [observed_replay] at target
  rcases le_abs.mp target with h | h <;> linarith

end C19Bell.FullRecord
