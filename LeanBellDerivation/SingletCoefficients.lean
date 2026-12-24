import LeanBellDerivation.SingletLaw

/-! The coefficients of an ordered bilinear readout. They are obtained
from separate preparations at a common corner. -/
noncomputable section
namespace C19Bell.SingletCoefficients
open LeanDirac (UniformCell2 CubicalCell8)
open SharedCorner (record)
open CornerPair (pair)

def up : UniformCell2 := ![1,0]
def down : UniformCell2 := ![0,1]

private def root : CubicalCell8 := fun _ => 1

theorem via_cube (h : ℝ) (u v : UniformCell2) :
    record h u v = 128 * (h:ℂ)^6 * pair u v root 6 := by
  have e := (CornerPair.live_record h u v root).2
  rw [CornerPair.native_memory] at e
  change record h u v * 1 = _ at e
  rwa [mul_one] at e

/-- Obtain the sign by exchanging the actual weighted corner operations. -/
theorem flip (h : ℝ) (u v : UniformCell2) : record h v u = -record h u v := by
  have e : pair v u root = -pair u v root := CornerPair.exchange _ _ _
  rw [via_cube, via_cube h u v, e, Pi.neg_apply, mul_neg]

def length (h : ℝ) := Real.sqrt
  (Complex.normSq (record h up up) + Complex.normSq (record h up down) +
   Complex.normSq (record h down up) + Complex.normSq (record h down down))

def normalized (h : ℝ) (u v : UniformCell2) := record h u v / (length h : ℂ)

theorem cross (h : ℝ) : record h up down = ((128*h^6 : ℝ) : ℂ) := by
  rw [via_cube, CornerPair.amplitude]
  simp [Exchange.det, root, up, down]

theorem length_eq {h : ℝ} (hh : 0 < h) : length h = (128*h^6) * Real.sqrt 2 := by
  unfold length
  rw [SharedCorner.record_self, SharedCorner.record_self, flip h up down, cross,
    Complex.normSq_neg, Complex.normSq_ofReal, map_zero]
  rw [show (0:ℝ) + 128*h^6 * (128*h^6) + 128*h^6 * (128*h^6) + 0 =
      (128*h^6)^2 * 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem singlet {h : ℝ} (hh : 0 < h) :
    normalized h up up = 0 ∧
    normalized h up down = 1 / (Real.sqrt 2 : ℂ) ∧
    normalized h down up = -(1 / (Real.sqrt 2 : ℂ)) ∧
    normalized h down down = 0 := by
  have nz : ((128*h^6 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have x : normalized h up down = 1 / (Real.sqrt 2 : ℂ) := by
    rw [normalized, cross, length_eq hh, Complex.ofReal_mul (128*h^6) (Real.sqrt 2)]
    simpa only [mul_one] using mul_div_mul_left (1:ℂ) (Real.sqrt 2 : ℂ) nz
  refine ⟨?_,x,?_,?_⟩
  · rw [normalized, SharedCorner.record_self, zero_div]
  · rw [← x, normalized, normalized, flip h up down, neg_div]
  · rw [normalized, SharedCorner.record_self, zero_div]

/-- A product of independent single-input amplitudes cannot reproduce
the ordered readout. There is no detector probability assumption here. -/
theorem not_product {h : ℝ} (hh : 0 < h) :
    ¬ ∃ f g : UniformCell2 → ℂ, ∀ u v, normalized h u v = f u * g v := by
  rintro ⟨f,g,e⟩
  obtain ⟨aa,ab,ba,_⟩ := singlet hh
  rw [e] at aa ab ba
  have nz : 1 / (Real.sqrt 2 : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  rcases mul_eq_zero.mp aa with eq | eq
  · rw [eq,zero_mul] at ab
    exact nz ab.symm
  · rw [eq,mul_zero] at ba
    exact (neg_ne_zero.mpr nz) ba.symm

open C19Born C19Born.Angles C19Pauli SingletLaw
open SpinTest (partner)

private theorem weights (T S x y z w d : ℝ) (p : 0 < S) (t : T = 2*S)
    (a : x = S*((1-d)/2)) (b : y = S*((1+d)/2)) (c : z = y) (e : w = x) :
    0 < T ∧ x/T = (1-d)/4 ∧ y/T = (1+d)/4 ∧ z/T = (1+d)/4 ∧ w/T = (1-d)/4 := by
  have pos : 0 < T := t.symm ▸ mul_pos (by norm_num) p
  have ratio (r : ℝ) : S * (r/2) / T = r/4 := by
    apply (div_eq_iff pos.ne').2
    rw [t]
    ring
  rw [c,e,a,b]
  exact ⟨pos, ratio _, ratio _, ratio _, ratio _⟩

/-- The four raw weights give the singlet target at any pair of axes.
They are different input experiments, not four outcomes of one experiment. -/
theorem axis_weights {h : ℝ} (hh : 0 < h) {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    let z := (axis u).dot (axis v)
    let T := total h u v
    0 < T ∧ intensity h u v / T = (1-z)/4 ∧
    intensity h u (partner v) / T = (1+z)/4 ∧
    intensity h (partner u) v / T = (1+z)/4 ∧
    intensity h (partner u) (partner v) / T = (1-z)/4 := by
  obtain ⟨a,b,c⟩ := channels h hu hv
  exact weights _ _ _ _ _ _ _ (scale_pos hh hu hv) (partition h hu hv)
    (intensity_law h hu hv) a b c

end C19Bell.SingletCoefficients
