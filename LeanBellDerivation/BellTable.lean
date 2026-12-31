import LeanBellDerivation.WordUniqueness
import LeanBellDerivation.SingletLaw

/-! Spin-basis coefficients of one joint table. No native history is
chosen or evolved by either setting. Squared norms are mathematical
weights. Their interpretation as event frequencies is not used. -/
noncomputable section
namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born C19Born.Angles C19Pauli
open OneWord (Coeff unit)
open SpinTest (partner other_axis)
open scoped ComplexConjugate

/-- Two bra indices contracted against all four entries of one table. -/
def amplitude (T : Coeff) (u v : UniformCell2) : ℂ :=
  ∑ i, ∑ j, conj (u i) * conj (v j) * T i j

/-- Divide out only the sizes of the two basis vectors. -/
def weight (T : Coeff) (u v : UniformCell2) : ℝ :=
  Complex.normSq (amplitude T u v) / (size u * size v)

def corr (T : Coeff) (u v : UniformCell2) : ℝ :=
  weight T u v - weight T u (partner v) -
    weight T (partner u) v + weight T (partner u) (partner v)

def table (T : Coeff) (u v : Bool → UniformCell2) (a b : Bool) : ℝ :=
  corr T (u a) (v b)

theorem contraction {T : Coeff} (hs : Origin.singlet T) (u v : UniformCell2) :
    amplitude T u v = conj (Exchange.det u v) * T 0 1 := by
  obtain ⟨a,b,_,c⟩ := hs
  simp [amplitude,Fin.sum_univ_two,a,b,c,Exchange.det]
  ring

theorem weight_law {T : Coeff} (hs : Origin.singlet T)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    weight T u v = Complex.normSq (T 0 1) * ((1 - (axis u).dot (axis v))/2) := by
  have pos := mul_pos (size_pos hu) (size_pos hv)
  have e := (div_eq_iff pos.ne').mp (Optics.overlap_angle hu hv)
  unfold weight
  rw [contraction hs,Complex.normSq_mul,Complex.normSq_conj,
    eq_sub_of_add_eq (SingletLaw.complement u v),e]
  apply (div_eq_iff pos.ne').mpr
  unfold Direction.dot
  ring

/-- A normalized single-word output has a fixed scale before settings
are specified. There is no renormalization by the sum of the outcomes. -/
theorem normalized {W : CubicalCell8} (nz : W 6 ≠ 0) :
    Origin.singlet (unit W) ∧ Complex.normSq (unit W 0 1) = 1/2 := by
  obtain ⟨p,a,b,c,d⟩ := OneWord.normalized W nz
  have q : Complex.normSq (unit W 0 1) = 1/2 := by
    rw [b,Complex.normSq_eq_norm_sq,norm_div,p,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine ⟨⟨a,d,?_,c.trans (congrArg Neg.neg b.symm)⟩,q⟩
  intro z
  rw [z,map_zero] at q
  norm_num at q

theorem weights {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    let T := unit W
    let d := (axis u).dot (axis v)
    weight T u v = (1-d)/4 ∧ weight T u (partner v) = (1+d)/4 ∧
    weight T (partner u) v = (1+d)/4 ∧ weight T (partner u) (partner v) = (1-d)/4 := by
  obtain ⟨s,p⟩ := normalized nz
  have a := SingletLaw.partner_ne hu
  have b := SingletLaw.partner_ne hv
  dsimp only
  rw [weight_law s hu hv,weight_law s hu b,weight_law s a hv,weight_law s a b,
    p,(other_axis u).2,(other_axis v).2]
  simp only [Direction.dot]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The two marginals are balanced on both sides, for every pair
of input directions. All four weights are squared norms. -/
theorem law {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    let T := unit W
    let a := weight T u v
    let b := weight T u (partner v)
    let c := weight T (partner u) v
    let d := weight T (partner u) (partner v)
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b+c+d = 1 ∧ a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = 1/2 ∧ b+d = 1/2 ∧
    corr T u v = -((axis u).dot (axis v)) := by
  have size_nonneg (z : UniformCell2) : 0 ≤ size z := by
    change 0 ≤ LeanDirac.uniformCell2Density z
    unfold LeanDirac.uniformCell2Density
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have pos (x y : UniformCell2) : 0 ≤ weight (unit W) x y :=
    div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (size_nonneg x) (size_nonneg y))
  obtain ⟨a,b,c,d⟩ := weights nz hu hv
  dsimp only
  refine ⟨pos _ _,pos _ _,pos _ _,pos _ _,?_⟩
  unfold corr
  rw [a,b,c,d]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem correlation {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    corr (unit W) u v = -((axis u).dot (axis v)) :=
  (law nz hu hv).2.2.2.2.2.2.2.2.2

end C19Bell.FixedPair
