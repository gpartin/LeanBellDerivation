import LeanBellDerivation.Exclusion.Pairs
import LeanBellDerivation.Contrast

/-! The angular contrast of shared-corner records. Every sign pair is a
different preparation. No binary detector outcomes enter these definitions. -/
noncomputable section
namespace C19Bell.SingletLaw
open C19Born C19Born.Angles C19Pauli LeanEinstein.Stage1
open LeanDirac (UniformCell2)
open SpinTest (partner other_axis)
open SharedCorner (record changeC flow)
open scoped ComplexConjugate

def intensity (h : ℝ) (u v : UniformCell2) := Complex.normSq (record h u v)

def total (h : ℝ) (u v : UniformCell2) :=
  intensity h u v + intensity h u (partner v) +
  intensity h (partner u) v + intensity h (partner u) (partner v)

/-- Signed product contrast of the four intensities, with no angular input. -/
def correlation (h : ℝ) (u v : UniformCell2) :=
  (intensity h u v - intensity h u (partner v) -
   intensity h (partner u) v + intensity h (partner u) (partner v)) / total h u v

def scale (h : ℝ) (u v : UniformCell2) := (128*h^6)^2 * (size u * size v)

theorem intensity_det (h : ℝ) (u v : UniformCell2) :
    intensity h u v = (128*h^6)^2 * Complex.normSq (Exchange.det u v) := by
  have a : ((128*h^6 : ℝ) : ℂ) = 128*(h:ℂ)^6 := by push_cast; rfl
  unfold intensity
  rw [SharedCorner.recorded, ← a, Complex.normSq_mul, Complex.normSq_ofReal, pow_two (128*h^6 : ℝ)]

/-- The χ signal is a difference against the original one-input control.
The factor 19 converts the two proven transfer coefficients to common units. -/
theorem complementary (h : ℝ) (u v : UniformCell2) :
    intensity h u (partner v) = 19^2 * Complex.normSq (changeC h u v) := by
  have hd : Exchange.det u (partner v) = conj (Optics.overlap u v) := by
    simp [Exchange.det, SpinTest.partner, Optics.overlap]
  have b : ((128/19*h^6 : ℝ) : ℂ) = 128/19*(h:ℂ)^6 := by push_cast; rfl
  rw [intensity_det, hd, Complex.normSq_conj, SharedCorner.substrate, ← b,
    Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem complement (u v : UniformCell2) :
    Complex.normSq (Exchange.det u v) + Complex.normSq (Optics.overlap u v) =
      size u * size v := by
  simp [Exchange.det, Optics.overlap, size, LeanDirac.uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

variable {u v : UniformCell2} {h : ℝ}

theorem intensity_law (h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    intensity h u v = scale h u v * ((1 - (axis u).dot (axis v))/2) := by
  have e := (div_eq_iff (mul_pos (size_pos hu) (size_pos hv)).ne').mp
    (Optics.overlap_angle hu hv)
  rw [intensity_det, eq_sub_of_add_eq (complement u v), e]
  unfold scale Direction.dot
  ring

theorem partner_ne (hu : u ≠ 0) : partner u ≠ 0 := by
  intro e
  have k := (other_axis u).1
  have p := size_pos hu
  change LeanDirac.uniformCell2Density (partner u) = LeanDirac.uniformCell2Density u at k
  rw [← k, e] at p
  simp [LeanDirac.uniformCell2Density] at p

theorem channels (h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    intensity h u (partner v) = scale h u v * ((1 + (axis u).dot (axis v))/2) ∧
    intensity h (partner u) v = intensity h u (partner v) ∧
    intensity h (partner u) (partner v) = intensity h u v := by
  rw [intensity_law h hu (partner_ne hv), intensity_law h (partner_ne hu) hv,
      intensity_law h (partner_ne hu) (partner_ne hv), intensity_law h hu hv]
  simp only [scale, (other_axis u).1, (other_axis u).2, (other_axis v).1,
    (other_axis v).2, Direction.dot]
  constructor
  · ring
  constructor <;> ring

theorem partition (h : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    total h u v = 2 * scale h u v := by
  obtain ⟨a,b,c⟩ := channels h hu hv
  unfold total
  rw [b, c, a, intensity_law h hu hv]
  ring

theorem scale_pos (hh : 0 < h) (hu : u ≠ 0) (hv : v ≠ 0) : 0 < scale h u v :=
  mul_pos (by positivity) (mul_pos (size_pos hu) (size_pos hv))

theorem correlation_law (hh : 0 < h) (hu : u ≠ 0) (hv : v ≠ 0) :
    correlation h u v = -((axis u).dot (axis v)) := by
  obtain ⟨a,b,c⟩ := channels h hu hv
  unfold correlation
  rw [partition h hu hv]
  apply (div_eq_iff (mul_pos (by norm_num) (scale_pos hh hu hv)).ne').2
  rw [b, c, a, intensity_law h hu hv]
  ring

theorem joint_readout (hh : 0 < h) (hu : u ≠ 0) (hv : v ≠ 0) :
    let x := intensity h u v
    let y := 19^2 * Complex.normSq (changeC h u v)
    0 < x + y ∧ (x - y) / (x + y) = correlation h u v := by
  dsimp only
  rw [← complementary, (channels h hu hv).1, intensity_law h hu hv, correlation_law hh hu hv]
  have p := scale_pos hh hu hv
  have t : scale h u v * ((1 - (axis u).dot (axis v))/2) +
      scale h u v * ((1 + (axis u).dot (axis v))/2) = scale h u v := by ring
  rw [t]
  exact ⟨p, (div_eq_iff p.ne').2 (by ring)⟩

/-- Each of the four inputs has the same free update rule. -/
def runs (h : ℝ) (u v : UniformCell2) : Prop :=
  ∀ a b : Bool, FreelyEvolves h (flow h (if a then partner u else u)
    (if b then partner v else v))

theorem four_live (h : ℝ) (u v : UniformCell2) : runs h u v :=
  fun _ _ => SharedCorner.live _ _ _

theorem realize_axis (a : Direction) (ha : a.dot a = 1) :
    ∃ u : UniformCell2, u ≠ 0 ∧ axis u = a := by
  obtain ⟨u,hu,aligned⟩ := realize a ha
  exact ⟨u,hu,(unique_axis ha hu aligned).symm⟩

/-- A single choice of spinors per angle works for every positive step.
The angle specifies only the axes used to prepare the two fields. -/
theorem all_angles (θ : ℝ) :
    ∃ u v : UniformCell2, u ≠ 0 ∧ v ≠ 0 ∧
      axis u = ⟨1,0,0⟩ ∧ axis v = ⟨Real.cos θ,Real.sin θ,0⟩ ∧
      ∀ h : ℝ, 0 < h → runs h u v ∧ correlation h u v = -Real.cos θ := by
  obtain ⟨u,hu,a⟩ := realize_axis ⟨1,0,0⟩ (by norm_num [Direction.dot])
  obtain ⟨v,hv,b⟩ := realize_axis ⟨Real.cos θ, Real.sin θ, 0⟩ (by
    simp only [Direction.dot]
    nlinarith [Real.sin_sq_add_cos_sq θ])
  refine ⟨u,v,hu,hv,a,b,fun h hh => ⟨four_live h u v, ?_⟩⟩
  rw [correlation_law hh hu hv,a,b]
  simp [Direction.dot]

def table (h : ℝ) (u v : Bool → UniformCell2) (a b : Bool) :=
  correlation h (u a) (v b)

theorem score_neg (E : Bool → Bool → ℝ) :
    score (fun a b => -E a b) = -score E := by unfold score; ring

theorem table_witness :
    ∃ u v : Bool → UniformCell2,
      (∀ a, u a ≠ 0 ∧ axis (u a) = inputAxis a) ∧
      (∀ b, v b ≠ 0 ∧ axis (v b) = analyzerAxis b) ∧
      ∀ h : ℝ, 0 < h → (∀ a b, runs h (u a) (v b)) ∧
        score (table h u v) = -(2 * Real.sqrt 2) := by
  choose u hu au using fun a => realize_axis (inputAxis a) (input_unit a)
  choose v hv av using fun b => realize_axis (analyzerAxis b) (analyzer_unit b)
  refine ⟨u,v,fun a => ⟨hu a,au a⟩,fun b => ⟨hv b,av b⟩,fun h hh =>
    ⟨fun _ _ => four_live _ _ _, ?_⟩⟩
  have e : score (fun a b => -table h u v a b) = 2 * Real.sqrt 2 := by
    apply contrast_score
    intro a b
    rw [table, correlation_law hh (hu a) (hv b), au, av, neg_neg]
  rw [score_neg] at e
  exact neg_eq_iff_eq_neg.mp e

end C19Bell.SingletLaw
