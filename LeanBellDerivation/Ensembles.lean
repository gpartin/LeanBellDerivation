import LeanBellDerivation.Outgoing

/-! What can be achieved when the source frequencies are allowed to
vary with the local dial pair? We do not choose these frequencies. -/
noncomputable section
namespace C19Bell.Outgoing
open LeanDirac (UniformCell2)
open C19Born.Optics (tip)

variable {ι : Type} [Fintype ι]

/-- Conditional fractions, e.g. actual counts divided by the total
count for that setting pair. Every trial contributes one product. -/
def observed (w : Bool → Bool → ι → ℝ) (F : ι → Bool → Bool → ℝ) (a b : Bool) :=
  ∑ i, w a b i * F i a b

def common (w : Bool → Bool → ι → ℝ) (i : ι) :=
  min (min (w false false i) (w false true i)) (min (w true false i) (w true true i))

private theorem one (f w : Bool → Bool → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (lo : ∀ a b, c ≤ w a b) (small : ∀ a b, |f a b| ≤ 1) (localScore : |score f| ≤ 2) :
    |score (fun a b => w a b * f a b)| ≤
      w false false + w false true + w true false + w true true - 2*c := by
  have rem (a b) : |(w a b - c) * f a b| ≤ w a b - c := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (lo a b))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (lo a b)) (small a b)
  have core : |c * score f| ≤ c * 2 := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left localScore hc
  have split : score (fun a b => w a b * f a b) = c * score f +
      (w false false - c) * f false false + (w false true - c) * f false true +
      (w true false - c) * f true false - (w true true - c) * f true true := by
    unfold score
    ring
  rw [split]
  have a := abs_le.mp (rem false false)
  have b := abs_le.mp (rem false true)
  have d := abs_le.mp (rem true false)
  have e := abs_le.mp (rem true true)
  have s := abs_le.mp core
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem overlap_bound (w : Bool → Bool → ι → ℝ) (F : ι → Bool → Bool → ℝ)
    (pos : ∀ a b i, 0 ≤ w a b i) (total : ∀ a b, ∑ i, w a b i = 1)
    (small : ∀ i a b, |F i a b| ≤ 1) (localScore : ∀ i, |score (F i)| ≤ 2) :
    |score (observed w F)| ≤ 4 - 2 * ∑ i, common w i := by
  have lo (i : ι) (a b : Bool) : common w i ≤ w a b i := by
    cases a <;> cases b <;> simp [common]
  have c (i) : 0 ≤ common w i := by simp only [common,le_min_iff,pos,and_self]
  have eq : score (observed w F) = ∑ i, score (fun a b => w a b i * F i a b) := by
    simp only [score,observed,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    one (F i) (fun a b => w a b i) (common w i) (c i) (lo i) (small i) (localScore i))
  refine h.trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,total,total,total,total]
  exact le_of_eq (by ring)

variable {h : ℝ} {D : ℕ} {l r : ι → UniformCell2}

/-- Use the setting read from the live fields of each laboratory. -/
def actual (h : ℝ) (D : ℕ) (u v l r : UniformCell2)
    (L : Meter (D+3) (sheet (-(D:ℤ)))) (R : Meter (D+3) (sheet D))
    (a b : Bool) : ℝ :=
  let f := (experiment h D u v l r).history h a b
  (L (settings D f).1 (traceAt _ _ f)).val * (R (settings D f).2 (traceAt _ _ f)).val

/-- No restriction to binary sources or a particular response law.
Even the local processing functions may depend on the preparation index. -/
theorem separated (hh : 0 < h) (far : 7 ≤ D)
    (u v : ι → UniformCell2) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (L : ι → Meter (D+3) (sheet (-(D:ℤ)))) (R : ι → Meter (D+3) (sheet D))
    (w : Bool → Bool → ι → ℝ) (pos : ∀ a b i, 0 ≤ w a b i)
    (total : ∀ a b, ∑ i, w a b i = 1) :
    let F := fun i => actual h D (u i) (v i) (l i) (r i) (L i) (R i)
    |score (observed w F)| ≤ 4 - 2 * ∑ i, common w i ∧
    (2 * Real.sqrt 2 ≤ |score (observed w F)| →
      1 - ∑ i, common w i ≥ Real.sqrt 2 - 1) := by
  intro F
  let t := fun i => experiment h D (u i) (v i) (l i) (r i)
  have eq (i : ι) : F i = product h (t i) (L i) (R i) := by
    funext a b
    dsimp only [F,actual]
    rw [physical_dials hh far (hl i) (hr i)]
    rfl
  have small (i : ι) (a b : Bool) : |F i a b| ≤ 1 := by
    rw [eq,product,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (L i a _).property).trans (R i b _).property
  have sc (i : ι) : |score (F i)| ≤ 2 := by
    rw [eq]
    exact trial_bound _ _ _ _
  have e := overlap_bound w F pos total small sc
  exact ⟨e,fun _ => by linarith⟩

theorem same_preparations (hh : 0 < h) (far : 7 ≤ D)
    (u v : ι → UniformCell2) (hl : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (L : ι → Meter (D+3) (sheet (-(D:ℤ)))) (R : ι → Meter (D+3) (sheet D))
    (p : ι → ℝ) (pos : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    let F := fun i => actual h D (u i) (v i) (l i) (r i) (L i) (R i)
    |score (observed (fun _ _ => p) F)| ≤ 2 := by
  have e := (separated hh far u v hl hr L R (fun _ _ => p)
    (fun _ _ => pos) (fun _ _ => total)).1
  simp only [common,min_self,total] at e
  norm_num at e
  exact e

end C19Bell.Outgoing
