/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import LeanBellDerivation.BellCeiling
import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Matrix.Order

/-! # Independent noncommutative target for the native joint record

This construction uses the existing normalized native one-word coefficients,
not an assumed singlet input. The native analyzer axes determine the two Pauli
matrices. Their tensor lifts are an actual Mathlib CHSH tuple, and their
matrix expectation is proved equal to the existing four-channel native
contrast. This supplies the independent operator interpretation of the
prepared joint readout, not a loophole-free physical Bell experiment.
-/

noncomputable section
namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born.Angles C19Pauli
open OneWord (unit Coeff)
open scoped ComplexConjugate Matrix MatrixOrder ComplexOrder

abbrev JointIndex := Fin 2 × Fin 2
abbrev JointMatrix := Matrix JointIndex JointIndex ℂ

/-- Analyzer matrix determined by the native Bloch-axis readout. -/
def analyzerMatrix (a : Direction) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = 0 then
      if j = 0 then a.z else (a.x : ℂ) - Complex.I * a.y
    else
      if j = 0 then (a.x : ℂ) + Complex.I * a.y else -(a.z : ℂ)

/-- Lift the native analyzer to either tensor index, fixing the other. -/
def leftMatrix (a : Direction) : JointMatrix := fun i j =>
  if i.2 = j.2 then analyzerMatrix a i.1 j.1 else 0

def rightMatrix (a : Direction) : JointMatrix := fun i j =>
  if i.1 = j.1 then analyzerMatrix a i.2 j.2 else 0

def tensorMatrix (a b : Direction) : JointMatrix := fun i j =>
  analyzerMatrix a i.1 j.1 * analyzerMatrix b i.2 j.2

private theorem analyzerMatrix_star (a : Direction) : star (analyzerMatrix a) = analyzerMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, analyzerMatrix, Complex.star_def, map_sub, map_add, map_mul] <;> ring

private theorem analyzerMatrix_sq (a : Direction) (ha : a.dot a = 1) :
    analyzerMatrix a ^ 2 = 1 := by
  have hd : a.x*a.x + a.y*a.y + a.z*a.z = 1 := by simpa [Direction.dot] using ha
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, analyzerMatrix, Matrix.one_apply]
  all_goals
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im] <;> nlinarith

/-- Both locally lifted observables are self-adjoint. -/
theorem leftMatrix_star (a : Direction) : star (leftMatrix a) = leftMatrix a := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases h : k = l
  · subst l
    simpa [leftMatrix, Matrix.star_apply] using congrFun (congrFun (analyzerMatrix_star a) i) j
  · simp [leftMatrix, Matrix.star_apply, h, Ne.symm h]

theorem rightMatrix_star (a : Direction) : star (rightMatrix a) = rightMatrix a := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases h : i = j
  · subst j
    simpa [rightMatrix, Matrix.star_apply] using congrFun (congrFun (analyzerMatrix_star a) k) l
  · simp [rightMatrix, Matrix.star_apply, h, Ne.symm h]

/-- Unit native Bloch axes give involutions, so these are precisely the
spectral ±1 operator observables required by the independent CHSH tuple. -/
theorem leftMatrix_sq (a : Direction) (ha : a.dot a = 1) : leftMatrix a ^ 2 = 1 := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases k <;> fin_cases l <;>
    simp [pow_two, leftMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]
  all_goals
    first
    | simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
        congrFun (congrFun (analyzerMatrix_sq a ha) i) j
    | rfl

theorem rightMatrix_sq (a : Direction) (ha : a.dot a = 1) : rightMatrix a ^ 2 = 1 := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, rightMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Finset.sum_add_distrib]
  all_goals
    first
    | simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
        congrFun (congrFun (analyzerMatrix_sq a ha) k) l
    | rfl

/-- The two local actions give the same tensor matrix in either order.
No same-side commuting assumption is made. -/
theorem left_rightMatrix_mul (a b : Direction) :
    leftMatrix a * rightMatrix b = tensorMatrix a b := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [leftMatrix, rightMatrix, tensorMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem right_leftMatrix_mul (a b : Direction) :
    rightMatrix b * leftMatrix a = tensorMatrix a b := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [leftMatrix, rightMatrix, tensorMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

theorem localMatrices_commute (a b : Direction) :
    leftMatrix a * rightMatrix b = rightMatrix b * leftMatrix a :=
  (left_rightMatrix_mul a b).trans (right_leftMatrix_mul a b).symm

/-- The actual four native spinor directions now instantiate Mathlib's
noncommutative CHSH tuple over the ordered star ring of complex matrices. -/
theorem native_joint_CHSHTuple (u v : Bool → UniformCell2)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    IsCHSHTuple (leftMatrix (axis (u false))) (leftMatrix (axis (u true)))
      (rightMatrix (axis (v false))) (rightMatrix (axis (v true))) where
  A₀_inv := leftMatrix_sq _ (axis_unit_of_input (hu false))
  A₁_inv := leftMatrix_sq _ (axis_unit_of_input (hu true))
  B₀_inv := rightMatrix_sq _ (axis_unit_of_input (hv false))
  B₁_inv := rightMatrix_sq _ (axis_unit_of_input (hv true))
  A₀_sa := leftMatrix_star _
  A₁_sa := leftMatrix_star _
  B₀_sa := rightMatrix_star _
  B₁_sa := rightMatrix_star _
  A₀B₀_commutes := localMatrices_commute _ _
  A₀B₁_commutes := localMatrices_commute _ _
  A₁B₀_commutes := localMatrices_commute _ _
  A₁B₁_commutes := localMatrices_commute _ _

/-- Coefficients of the actual normalized native two-index record. -/
def nativeVector (W : CubicalCell8) : JointIndex → ℂ :=
  fun i => unit W i.1 i.2

def expectation (W : CubicalCell8) (M : JointMatrix) : ℝ :=
  (star (nativeVector W) ⬝ᵥ (M *ᵥ nativeVector W)).re

/-- The native normalization and antisymmetric entries give unit norm
without adding any measurement postulate. -/
theorem nativeVector_norm (W : CubicalCell8) (nz : W 6 ≠ 0) :
    ∑ i, Complex.normSq (nativeVector W i) = 1 := by
  obtain ⟨s,p⟩ := normalized nz
  obtain ⟨h00,h11,_,h10⟩ := s
  simp [nativeVector, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h11, h10, p]

/-- The actual matrix expectation of the native record equals the previously
derived signed Bloch-dot correlation. This is the key transport identity,
not a postulated identification of two tables. -/
theorem native_expectation_tensor (W : CubicalCell8) (nz : W 6 ≠ 0)
    (a b : Direction) :
    expectation W (tensorMatrix a b) = -(a.dot b) := by
  obtain ⟨s,p⟩ := normalized nz
  obtain ⟨h00,h11,_,h10⟩ := s
  have hp : (unit W 0 1).re * (unit W 0 1).re +
      (unit W 0 1).im * (unit W 0 1).im = 1/2 := by
    simpa only [Complex.normSq_apply] using p
  unfold expectation nativeVector tensorMatrix
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    analyzerMatrix, h00,h11,h10, Direction.dot, Complex.star_def, Complex.mul_re, Complex.mul_im]
  linear_combination (-2*(a.x*b.x+a.y*b.y+a.z*b.z))*hp

/-- Both sides of the equality use native readouts: axes from nonzero
native inputs, amplitudes from the existing normalized one-word record. -/
theorem native_expectation_corr (W : CubicalCell8) (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    expectation W (leftMatrix (axis u) * rightMatrix (axis v)) =
      corr (unit W) u v := by
  rw [left_rightMatrix_mul, native_expectation_tensor W nz,
    correlation nz hu hv]

/-- The independent matrix inequality applies to the exact tuple determined
by the native axes; the result is an operator-order bound, strictly stronger
than merely matching the four displayed scalar values. -/
theorem native_joint_mathlib_operator_bound (u v : Bool → UniformCell2)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    leftMatrix (axis (u false)) * rightMatrix (axis (v false)) +
      leftMatrix (axis (u false)) * rightMatrix (axis (v true)) +
      leftMatrix (axis (u true)) * rightMatrix (axis (v false)) -
      leftMatrix (axis (u true)) * rightMatrix (axis (v true)) ≤
      Real.sqrt 2 ^ 3 • (1 : JointMatrix) :=
  tsirelson_inequality _ _ _ _ (native_joint_CHSHTuple u v hu hv)

/-- Matrix expectations preserve sums and differences with the same native
word held fixed. -/
theorem expectation_add (W : CubicalCell8) (M N : JointMatrix) :
    expectation W (M+N) = expectation W M + expectation W N := by
  simp [expectation, Matrix.add_mulVec, dotProduct_add]

theorem expectation_sub (W : CubicalCell8) (M N : JointMatrix) :
    expectation W (M-N) = expectation W M - expectation W N := by
  simp [expectation, Matrix.sub_mulVec, dotProduct_sub]

/-- Positive semidefinite order is the independently defined matrix order,
and the normalized native vector defines a positive expectation on it. -/
theorem expectation_mono (W : CubicalCell8) {M N : JointMatrix} (h : M ≤ N) :
    expectation W M ≤ expectation W N := by
  have hp := h.posSemidef.re_dotProduct_nonneg (nativeVector W)
  change 0 ≤ expectation W (N-M) at hp
  rw [expectation_sub] at hp
  linarith

theorem expectation_one (W : CubicalCell8) (nz : W 6 ≠ 0) :
    expectation W 1 = 1 := by
  unfold expectation
  rw [Matrix.one_mulVec]
  have hs := nativeVector_norm W nz
  simp only [dotProduct, Complex.sum_re]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply] <;> ring

theorem expectation_smul (W : CubicalCell8) (r : ℝ) (M : JointMatrix) :
    expectation W (r • M) = r * expectation W M := by
  unfold expectation
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp [Complex.real_smul, Complex.mul_re]

/-- Transport the externally checked Tsirelson operator inequality through
the native expectation, which has already been identified with each native
four-channel correlation. This is the upper bound for the actual same-word
table, complementary to the native absolute-value and optimality proof. -/
theorem native_joint_mathlib_score_bound {W : CubicalCell8} (nz : W 6 ≠ 0)
    (u v : Bool → UniformCell2) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    score (table (unit W) u v) ≤ 2 * Real.sqrt 2 := by
  have h := expectation_mono W (native_joint_mathlib_operator_bound u v hu hv)
  rw [expectation_sub, expectation_add, expectation_add, expectation_smul,
    expectation_one W nz, mul_one] at h
  rw [native_expectation_corr W nz (hu false) (hv false),
    native_expectation_corr W nz (hu false) (hv true),
    native_expectation_corr W nz (hu true) (hv false),
    native_expectation_corr W nz (hu true) (hv true)] at h
  unfold table score
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [h, Real.sqrt_nonneg 2, congrArg (fun x : ℝ => x * Real.sqrt 2) hs]

end C19Bell.FixedPair
