import LeanBellDerivation.BellTable

/-! A sharp bound for the joint spin table over every choice of the
four axes. The maximizing directions are witnesses, not a premise. -/
noncomputable section
namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born.Angles C19Pauli
open OneWord (unit)

private theorem squares (r : ℝ) (hr : r^2 = 2) (a b c d : ℝ) :
    r * (a*c + a*d + b*c - b*d) ≤ a^2 + b^2 + c^2 + d^2 := by
  have eq : (r*a-c-d)^2 + (r*b-c+d)^2 =
      2*(a^2+b^2+c^2+d^2 - r*(a*c+a*d+b*c-b*d)) := by
    linear_combination (a^2+b^2)*hr
  linarith only [eq,sq_nonneg (r*a-c-d),sq_nonneg (r*b-c+d)]

theorem axes (a b c d : Direction)
    (ha : a.dot a = 1) (hb : b.dot b = 1) (hc : c.dot c = 1) (hd : d.dot d = 1) :
    |a.dot c + a.dot d + b.dot c - b.dot d| ≤ 2 * Real.sqrt 2 := by
  have lim (r : ℝ) (hr : r^2 = 2) :
      r * (a.dot c + a.dot d + b.dot c - b.dot d) ≤ 4 := by
    unfold Direction.dot at *
    linarith only [ha,hb,hc,hd,squares r hr a.x b.x c.x d.x,
      squares r hr a.y b.y c.y d.y,squares r hr a.z b.z c.z d.z]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp
  rw [show ∀ x : ℝ, Real.sqrt 2 * |x| = |Real.sqrt 2 * x| from
    fun x => by rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]]
  apply abs_le.mpr
  constructor
  · linarith only [h,lim (-Real.sqrt 2) (by rw [neg_sq,h])]
  · linarith only [h,lim (Real.sqrt 2) h]

theorem ceiling {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : Bool → UniformCell2} (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    |score (table (unit W) u v)| ≤ 2 * Real.sqrt 2 := by
  have e : (fun a b => -table (unit W) u v a b) =
      fun a b => (axis (u a)).dot (axis (v b)) := by
    funext a b
    rw [table,correlation nz (hu a) (hv b),neg_neg]
  have z := axes _ _ _ _ (axis_unit_of_input (hu false)) (axis_unit_of_input (hu true))
    (axis_unit_of_input (hv false)) (axis_unit_of_input (hv true))
  rw [← abs_neg,← SingletLaw.score_neg,e]
  exact z

/-- Fixed directions, independent of the word, preparation and time step. -/
theorem optimal :
    ∃ u v : Bool → UniformCell2,
      (∀ i, u i ≠ 0 ∧ axis (u i) = inputAxis i) ∧
      (∀ j, v j ≠ 0 ∧ axis (v j) = analyzerAxis j) ∧
      ∀ W : CubicalCell8, W 6 ≠ 0 →
        score (table (unit W) u v) = -(2 * Real.sqrt 2) := by
  choose u hu au using fun i => SingletLaw.realize_axis (inputAxis i) (input_unit i)
  choose v hv av using fun i => SingletLaw.realize_axis (analyzerAxis i) (analyzer_unit i)
  refine ⟨u,v,fun i => ⟨hu i,au i⟩,fun i => ⟨hv i,av i⟩,?_⟩
  intro W nz
  have h : score (fun i j => -table (unit W) u v i j) = 2 * Real.sqrt 2 := by
    apply contrast_score
    intro i j
    rw [table,correlation nz (hu i) (hv j),au,av,neg_neg]
  rw [SingletLaw.score_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end C19Bell.FixedPair
