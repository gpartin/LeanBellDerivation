import LeanBellDerivation.TrialRates

/-! Full local records in the existing three-corner experiment. The
two output functions take local transcripts, never a source label. -/
noncomputable section
namespace C19Bell.FullRecord
open InternalChoice Repeated C19Born LeanEinstein.Stage1
open C19Born.Optics (tip)
open LeanDirac (UniformCell2)

abbrev Reading := {r : ℝ // |r| ≤ 1}
abbrev Groups := Bool → Bool → Finset ℕ

def groups (dial : ℕ → Bool × Bool) (N : ℕ) : Groups :=
  fun a b => (Finset.range N).filter fun j => dial j = (a,b)

def complete (G : Groups) := ∀ a b, (G a b).Nonempty

/-- Equal weight per actual observation within each pair. -/
def mean (G : Groups) (X : ℕ → ℝ) (a b : Bool) :=
  (∑ j ∈ G a b, X j) / ((G a b).card : ℝ)

def joint (G : Groups) (X Y : ℕ → ℝ) :=
  mean G (fun j => X j * Y j)

/-- How far both records move together from a pair of local references.
References are used only to analyze the data after taking the readings. -/
def residual (G : Groups) (X Y : ℕ → ℝ) (l r : Bool → Reading) (a b : Bool) :=
  mean G (fun j => (X j - (l a).val) * (Y j - (r b).val)) a b

theorem identity (G : Groups) (ok : complete G) (X Y : ℕ → ℝ)
    (l r : Bool → Reading) (a b : Bool) :
    joint G X Y a b + (l a).val * (r b).val =
      residual G X Y l r a b + (l a).val * mean G Y a b + (r b).val * mean G X a b := by
  have pos : 0 < ((G a b).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (ok a b)
  have e (j) : (X j - (l a).val) * (Y j - (r b).val) =
      X j * Y j - (l a).val * Y j - (r b).val * X j + (l a).val * (r b).val := by ring
  simp only [joint, residual, mean, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- No independence or binary source assumed. δ bounds the local means
and ρ bounds the measured remainder in each of the four groups. -/
theorem bound (G : Groups) (ok : complete G) (X Y : ℕ → ℝ) (l r : Bool → Reading)
    {δ ρ : ℝ} (left : ∀ a b, |mean G X a b| ≤ δ)
    (right : ∀ a b, |mean G Y a b| ≤ δ)
    (rest : ∀ a b, |residual G X Y l r a b| ≤ ρ) :
    |score (joint G X Y)| ≤ 2 + 8 * δ + 4 * ρ := by
  let base := fun a b => (l a).val * (r b).val
  let err := fun a b => joint G X Y a b + base a b
  have hb : |score base| ≤ 2 :=
    four_numbers (l false).property (l true).property (r false).property (r true).property
  have pair (a b) : |err a b| ≤ ρ + δ + δ := by
    unfold err base
    rw [identity G ok]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (rest a b)
        ((mul_le_of_le_one_left (abs_nonneg _) (l a).property).trans (right a b))
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (r b).property).trans (left a b)
  have total : |score err| ≤ 8 * δ + 4 * ρ := by
    unfold score
    have e := abs_le.mp (pair false false)
    have g := abs_le.mp (pair false true)
    have k := abs_le.mp (pair true false)
    have j := abs_le.mp (pair true true)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : score (joint G X Y) = score err - score base := by
    unfold score err
    ring
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add total hb).trans (by linarith))

variable {n m : ℕ} {A B : Set Site}

/-- Exclude only the other selector's preparation region. The entire
central region, including the source, is allowed in both pasts. -/
def LeftSafe (n : ℕ) (A : Set Site) :=
  ∀ x ∈ A, ∀ y, Past n x y → y 0 ≤ tip 0 0 + 3

def RightSafe (m : ℕ) (B : Set Site) :=
  ∀ x ∈ B, ∀ y, Past m x y → tip 0 0 - 3 ≤ y 0

theorem window (hl : ∀ x ∈ A, x 0 + (n:ℤ) ≤ tip 0 0 + 3)
    (hr : ∀ y ∈ B, tip 0 0 - 3 ≤ y 0 - (m:ℤ)) :
    LeftSafe n A ∧ RightSafe m B :=
  ⟨fun x hx _ p => (axis_bound p 0).2.trans (hl x hx),
   fun y hy _ p => (hr y hy).trans (axis_bound p 0).1⟩

theorem lab_window :
    LeftSafe 11 {atLab (-8)} ∧ RightSafe 11 {atLab 8} := by
  apply window
  · intro x hx
    have e : x = atLab (-8) := hx
    rw [e]
    change tip 0 0 + (-8) + (11:ℤ) ≤ tip 0 0 + 3
    omega
  · intro x hx
    have e : x = atLab 8 := hx
    rw [e]
    change tip 0 0 - 3 ≤ tip 0 0 + 8 - (11:ℤ)
    omega

theorem left_trace (h : ℝ) (u : UniformCell2) (safe : LeftSafe n A) (s a b : Bool) :
    traceAt n A (world h u s a b) = traceAt n A (world h u s a false) := by
  apply trace_eq (free _ _ _) (free _ _ _)
  intro x hx y p
  have le := safe x hx y p
  simp only [run, LeanEinstein.Stage1.InfiniteDynamics.evolve, initial, fill, cell, ite_eq_right (not_lt.mpr le), and_self]

theorem right_trace (h : ℝ) (u : UniformCell2) (safe : RightSafe m B) (s a b : Bool) :
    traceAt m B (world h u s a b) = traceAt m B (world h u s false b) := by
  apply trace_eq (free _ _ _) (free _ _ _)
  intro x hx y p
  have le := safe x hx y p
  simp only [run, LeanEinstein.Stage1.InfiniteDynamics.evolve, initial, fill, cell, ite_eq_right (not_lt.mpr le), and_self]

/-- Use the actual internal setting recorded on each freely evolved history. -/
def leftRead (L : Meter n A) (f : History) :=
  (L (settings f).1 (traceAt n A f)).val

def rightRead (R : Meter m B) (f : History) :=
  (R (settings f).2 (traceAt m B f)).val

def leftRef (h : ℝ) (u : UniformCell2) (L : Meter n A) (a : Bool) :=
  L a (traceAt n A (world h u false a false))

def rightRef (h : ℝ) (u : UniformCell2) (R : Meter m B) (b : Bool) :=
  R b (traceAt m B (world h u true false b))

/-- For each preparation, at least one entire local record matches
its reference. This property is derived before averaging. -/
theorem vanishes {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0)
    (sa : LeftSafe n A) (sb : RightSafe m B) (L : Meter n A) (R : Meter m B)
    (f : ℕ → History) (prep : ∀ j, ∃ i, f j = samples h u i) (N : ℕ) (a b : Bool) :
    residual (groups (fun j => settings (f j)) N) (fun j => leftRead L (f j))
      (fun j => rightRead R (f j)) (leftRef h u L) (rightRef h u R) a b = 0 := by
  unfold residual mean
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  obtain ⟨⟨s,c,d⟩,e⟩ := prep j
  have ab := (Finset.mem_filter.mp hj).2
  change settings (f j) = (a,b) at ab
  rw [e, (readings hh hu _).2.2.2] at ab
  change (c,d) = (a,b) at ab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ab
  dsimp only
  rw [e]
  unfold leftRead rightRead
  rw [(readings hh hu _).2.2.2]
  cases s
  · apply mul_eq_zero.mpr
    left
    change (L c (traceAt n A (world h u false c d))).val - _ = 0
    rw [left_trace h u sa]
    exact sub_self _
  · apply mul_eq_zero.mpr
    right
    change (R d (traceAt m B (world h u true c d))).val - _ = 0
    rw [right_trace h u sb]
    exact sub_self _

/-- General detector functions on both complete local transcripts. The
list of preparations may repeat, in any order and with arbitrary counts. -/
theorem local_bound {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0)
    (sa : LeftSafe n A) (sb : RightSafe m B) (L : Meter n A) (R : Meter m B)
    (f : ℕ → History) (prep : ∀ j, ∃ i, f j = samples h u i) (N : ℕ) {δ : ℝ} :
    let G := groups (fun j => settings (f j)) N
    let X := fun j => leftRead L (f j)
    let Y := fun j => rightRead R (f j)
    complete G → (∀ a b, |mean G X a b| ≤ δ) → (∀ a b, |mean G Y a b| ≤ δ) →
    |score (joint G X Y)| ≤ 2 + 8*δ := by
  intro G X Y ok left right
  have zero (a b) : |residual G X Y (leftRef h u L) (rightRef h u R) a b| ≤ 0 := by
    rw [vanishes hh hu sa sb L R f prep N a b, abs_zero]
  simpa only [mul_zero, add_zero] using bound G ok X Y _ _ left right zero

theorem balanced {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0)
    (sa : LeftSafe n A) (sb : RightSafe m B) (L : Meter n A) (R : Meter m B)
    (f : ℕ → History) (prep : ∀ j, ∃ i, f j = samples h u i) (N : ℕ) :
    let G := groups (fun j => settings (f j)) N
    let X := fun j => leftRead L (f j)
    let Y := fun j => rightRead R (f j)
    complete G → (∀ a b, mean G X a b = 0) → (∀ a b, mean G Y a b = 0) →
    |score (joint G X Y)| ≤ 2 ∧ |score (joint G X Y)| < 2 * Real.sqrt 2 := by
  intro G X Y ok left right
  have e : |score (joint G X Y)| ≤ 2 := by
    simpa only [mul_zero, add_zero] using local_bound hh hu sa sb L R f prep N
      (δ := 0) ok (fun a b => by rw [left, abs_zero]) (fun a b => by rw [right, abs_zero])
  exact ⟨e,e.trans_lt above_two⟩

open Filter Topology

/-- A bound that holds with arbitrary frequencies still applies if the
measured means only approach zero after many preparations. -/
theorem long_run {h : ℝ} (hh : 0 < h) {u : UniformCell2} (hu : u ≠ 0)
    (sa : LeftSafe n A) (sb : RightSafe m B) (L : Meter n A) (R : Meter m B)
    (f : ℕ → History) (prep : ∀ j, ∃ i, f j = samples h u i) :
    let G := groups (fun j => settings (f j))
    let X := fun j => leftRead L (f j)
    let Y := fun j => rightRead R (f j)
    (∀ᶠ N in atTop, complete (G N)) →
    (∀ a b, Tendsto (fun N => mean (G N) X a b) atTop (𝓝 0)) →
    (∀ a b, Tendsto (fun N => mean (G N) Y a b) atTop (𝓝 0)) →
    ¬ Tendsto (fun N => |score (joint (G N) X Y)|) atTop (𝓝 (2 * Real.sqrt 2)) := by
  intro G X Y ok left right lim
  let δ := (2 * Real.sqrt 2 - 2) / 16
  have pos : |(0:ℝ)| < δ := by rw [abs_zero]; unfold δ; linarith [above_two]
  have l : ∀ᶠ N in atTop, ∀ a b, |mean (G N) X a b| < δ :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((left a b).abs).eventually (gt_mem_nhds pos)
  have r : ∀ᶠ N in atTop, ∀ a b, |mean (G N) Y a b| < δ :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((right a b).abs).eventually (gt_mem_nhds pos)
  have ub : 2 * Real.sqrt 2 ≤ 2 + 8*δ := by
    apply le_of_tendsto lim
    filter_upwards [ok,l,r] with N full hl hr
    exact local_bound hh hu sa sb L R f prep N full (fun a b => (hl a b).le)
      (fun a b => (hr a b).le)
  unfold δ at ub
  linarith [above_two]

end C19Bell.FullRecord
