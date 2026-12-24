import LeanBellDerivation.Contrast
import LeanBellDerivation.Exclusion.Pairs
import LeanBellDerivation.SingletLaw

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
theorem common_bound (h : ℝ) (t : Ω → Trial n A B) (L : Meter n A) (R : Meter n B)
    (μ : Average Ω) :
    |score (fun a b => μ.eval (fun i => product h (t i) L R a b))| ≤ 2 := by
  let f := fun a b (i : Ω) => product h (t i) L R a b
  let s := fun i => score (product h (t i) L R)
  have hb (a b) : ∃ M, ∀ i, |f a b i| ≤ M := by
    refine ⟨1, fun i => ?_⟩
    let u := (t i).history h a b
    change |(L a (traceAt n A u)).val * (R b (traceAt n B u)).val| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (L a (traceAt n A u)).property).trans
      (R b (traceAt n B u)).property
  have hs : ∃ M, ∀ i, |s i| ≤ M := ⟨2, fun i => trial_bound h (t i) L R⟩
  have hc (c : ℝ) : ∃ M, ∀ _ : Ω, |c| ≤ M := ⟨|c|, fun _ => le_rfl⟩
  have bound : |μ.eval s| ≤ 2 := by
    apply abs_le.mpr
    constructor
    · rw [← μ.const (-2)]
      exact μ.mono _ _ (hc _) hs fun i => (abs_le.mp (trial_bound h (t i) L R)).1
    · rw [← μ.const 2]
      exact μ.mono _ _ hs (hc _) fun i => (abs_le.mp (trial_bound h (t i) L R)).2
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
end C19Bell
