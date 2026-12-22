import LeanBellDerivation.CHSH
import LeanBornRuleDerivation.Bridge

/-! Single-system comparison. The first setting physically changes the pulse.
No two-particle state or joint detection probability is used. -/
noncomputable section
namespace C19Bell
open LeanEinstein.Stage1 C19Born C19Born.Angles C19Pauli
open LeanDirac (UniformCell2)

def inputAxis : Bool → Direction
  | false => ⟨1, 0, 0⟩
  | true => ⟨0, 1, 0⟩

def analyzerAxis : Bool → Direction
  | false => ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0⟩
  | true => ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0⟩

theorem input_unit (a : Bool) : (inputAxis a).dot (inputAxis a) = 1 := by
  cases a <;> norm_num [inputAxis, Direction.dot]

theorem analyzer_unit (b : Bool) : (analyzerAxis b).dot (analyzerAxis b) = 1 := by
  have e : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases b <;> simp only [analyzerAxis, Direction.dot] <;> nlinarith

def contrast (h : ℝ) (v : Bool → UniformCell2) (p : Bool → C19Born.Field)
    (a b : Bool) : ℝ :=
  (Optics.pair h (p b) (v a)).1 - (Optics.pair h (p b) (v a)).2

/-- References are chosen for the analyzer only. Both prepared spinors work
with both sets of references for every positive time step. -/
theorem face_table :
    ∃ (v : Bool → UniformCell2) (p : Bool → C19Born.Field),
      (∀ a, v a ≠ 0 ∧ Aligned (inputAxis a) (v a)) ∧
      ∀ h : ℝ, 0 < h → ∀ a b,
        FreelyEvolves h (run h (p b) (Optics.pulse (v a))) ∧
        contrast h v p a b = (inputAxis a).dot (analyzerAxis b) := by
  choose v hv ha using fun a => realize (inputAxis a) (input_unit a)
  choose p hp using fun b => Optics.combined 1 (analyzerAxis b) (analyzer_unit b)
  refine ⟨v, p, fun a => ⟨hv a, ha a⟩, ?_⟩
  intro h hh a b
  have ht : 0 < Live.turn 1 (-Complex.I) := by rw [Optics.positive_example]; norm_num
  obtain ⟨_, hf, _, e, _⟩ := hp b hh (hv a) ht 0 0
  refine ⟨hf, ?_⟩
  unfold contrast
  rw [e]
  dsimp only
  rw [component_ratio 1 (hv a), component_ratio 1 (hv a),
    aligned_share 1 (hv a) (input_unit a) (ha a) _ (analyzer_unit b) 1 (by norm_num),
    aligned_share 1 (hv a) (input_unit a) (ha a) _ (analyzer_unit b) (-1) (by norm_num)]
  ring

theorem contrast_score {C : Bool → Bool → ℝ}
    (hc : ∀ a b, C a b = (inputAxis a).dot (analyzerAxis b)) :
    score C = 2 * Real.sqrt 2 := by
  simp only [score, hc, inputAxis, analyzerAxis, Direction.dot]
  ring

theorem above_two : 2 < 2 * Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

/-- Even the best uniform approximation by a separated correlation table
must miss at least one setting pair by (√2 - 1)/2. -/
theorem mismatch (C E : Bool → Bool → ℝ)
    (hc : score C = 2 * Real.sqrt 2) (he : |score E| ≤ 2) :
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |C a b - E a b| := by
  by_contra! bad
  have h₀ := (abs_lt.mp (bad false false)).2
  have h₁ := (abs_lt.mp (bad false true)).2
  have h₂ := (abs_lt.mp (bad true false)).2
  have h₃ := (abs_lt.mp (bad true true)).1
  have h₄ := (abs_le.mp he).2
  unfold score at hc h₄
  linarith

end C19Bell
