import LeanBellDerivation.SingleCube

/-! Continuous dependence of the actual single-cube record under a turn
of the second spin through its partner at exactly fixed strength. -/
noncomputable section
namespace C19Bell.Point.Turn
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open LeanDirac (UniformCell2)
open C19Born.Optics (tip quarter)
open SharedCorner (flow seed)
open Outgoing (initial fill)
open Front (scene)
open SpinTest (partner)
open scoped ComplexConjugate

private theorem continuous_const' (z : ℂ) : Continuous (fun _ : ℝ => z) := continuous_const

private theorem continuous_total {ι : Type} [Fintype ι] {F : ℝ → ι → ℂ}
    (a : ∀ i, Continuous (fun t => F t i)) : Continuous (fun t => ∑ i, F t i) :=
  continuous_finsetSum _ fun i _ => a i

def VectorPath (v : ℝ → C3) := ∀ j, Continuous (fun t => v t j)
def FieldPath (q : ℝ → C19Born.Field) : Prop :=
  (∀ x, VectorPath (fun t => (q t).psi x)) ∧ (∀ x, VectorPath (fun t => (q t).chi x))

theorem density_path {v : ℝ → C3} (a : VectorPath v) :
    Continuous (fun t => (density (v t) : ℂ)) := by
  simp only [density, Complex.ofReal_sum, ← Complex.mul_conj]
  exact continuous_total (F := fun t j => v t j * conj (v t j)) fun j => (a j).mul (a j).star

theorem wedge_path {v w : ℝ → C3} (a : VectorPath v) (b : VectorPath w) :
    VectorPath (fun t => wedge (v t) (w t)) := by
  intro j
  fin_cases j <;> simp only [wedge] <;>
    exact ((a _).mul (b _)).sub ((a _).mul (b _))

theorem adj_path {v w : ℝ → C3} (a : VectorPath v) (b : VectorPath w) :
    VectorPath (fun t => adj (v t) (w t)) := by
  intro j
  fin_cases j <;> simp only [adj]
  · have neg : Continuous (fun t => -conj (v t 1)) := by
      exact (a 1).star.neg
    exact (neg.mul (b 0)).sub ((a 2).star.mul (b 1))
  · exact ((a 0).star.mul (b 0)).sub ((a 2).star.mul (b 2))
  · exact ((a 0).star.mul (b 1)).add ((a 1).star.mul (b 2))

theorem lap_path {v : ℝ → Site → C3} (a : ∀ x, VectorPath (fun t => v t x)) (x : Site) :
    VectorPath (fun t => lap (v t) x) := by
  intro j
  exact continuous_total (F := fun t d => (c19Weight d : ℂ) *
    (v t x j - v t (infiniteGeometry.neighbor x d) j))
    fun d => (continuous_const' _).mul ((a x j).sub (a _ j))

theorem forces {q : ℝ → C19Born.Field} (a : FieldPath q) (x : Site) :
    VectorPath (fun t => gradP (q t) x) ∧ VectorPath (fun t => gradC (q t) x) := by
  have area : VectorPath (fun t => areaLap (q t) x) :=
    lap_path (v := fun t y => wedge ((q t).chi y) ((q t).psi y))
      (fun y => wedge_path (a.2 y) (a.1 y)) x
  have pc := density_path (a.2 x)
  have pp := density_path (a.1 x)
  constructor
  · intro j
    simp only [gradP, c3Add, c3ScaleReal, Complex.ofReal_add]
    exact ((pc.add pp).mul (a.1 x j)).add
      ((continuous_const' _).mul (adj_path (a.2 x) area j))
  · intro j
    simp only [gradC, c3Add, c3ScaleReal, Complex.ofReal_add, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, div_eq_mul_inv]
    have radial := ((continuous_const' ((3 : ℝ) : ℂ)).mul
      ((pc.sub (continuous_const' (((19 : ℝ) : ℂ)^2))).pow 5)).mul
      (continuous_const' ((((19 : ℝ) : ℂ)^8)⁻¹))
    exact ((pp.add radial).mul (a.2 x j)).add
      (((continuous_const' _).mul (adj_path (a.1 x) area j)).add
        ((continuous_const' _).mul (lap_path (v := fun t => (q t).chi) a.2 x j)))

theorem run_path (h : ℝ) {p q : ℝ → C19Born.Field} (a : FieldPath p) (b : FieldPath q)
    (n : ℕ) : FieldPath (fun t => run h (p t) (q t) n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact a
  | one => exact b
  | more n prev curr =>
    simp only [run, LeanEinstein.Stage1.InfiniteDynamics.evolve]
    constructor
    · intro x j
      exact (((continuous_const' 2).mul (curr.1 x j)).sub (prev.1 x j)).sub
        ((continuous_const' ((h:ℂ)^2)).mul ((forces curr x).1 j))
    · intro x j
      exact (((continuous_const' 2).mul (curr.2 x j)).sub (prev.2 x j)).sub
        ((continuous_const' ((h:ℂ)^2)).mul ((forces curr x).2 j))


/-- Same input strength throughout. The endpoints give exactly the two
comparisons used by the shared corner. -/
def rotated (u : UniformCell2) (t : ℝ) : UniformCell2 :=
  fun j => (Real.cos t : ℂ)*u j + (Real.sin t : ℂ)*partner u j

theorem strength (u : UniformCell2) (t : ℝ) : Angles.size (rotated u t) = Angles.size u := by
  change LeanDirac.uniformCell2Density (rotated u t) = LeanDirac.uniformCell2Density u
  simp [rotated,partner,LeanDirac.uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    -Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination ((u 0).re^2 + (u 0).im^2 + (u 1).re^2 + (u 1).im^2) *
    Real.sin_sq_add_cos_sq t

theorem ends (u : UniformCell2) :
    rotated u 0 = u ∧ rotated u (Real.pi/2) = partner u := by
  constructor <;> funext j <;> simp [rotated]

private theorem start (h : ℝ) (D : ℕ) (u l r : UniformCell2) (a b : Bool)
    (j : ℕ) (hj : j ≤ 1) :
    FieldPath (fun t => initial h D u (rotated u t) l r a b j) := by
  have rot (i : Fin 2) : Continuous (fun t => rotated u t i) := by
    unfold rotated
    fun_prop
  have src : FieldPath (fun t => flow h u (rotated u t) j) := by
    have lift (w : ℝ → UniformCell2) (p : ∀ i, Continuous (fun t => w t i)) :
        VectorPath (fun t => Action.lift2 (w t)) := by
      intro i
      fin_cases i
      · exact p 0
      · exact p 1
      · exact continuous_const
    have k (v : UniformCell2) (w : ℝ → UniformCell2) (p : ∀ i, Continuous (fun t => w t i)) :
        FieldPath (fun t => seed v (w t)) := by
      constructor
      · intro x
        by_cases e : x = tip 8
        · simp only [seed,ite_eq_left e]
          exact fun _ => continuous_const
        by_cases z : x = tip 1
        · simp only [seed,ite_eq_right e,ite_eq_left z]
          exact lift w p
        simp only [seed,ite_eq_right e,ite_eq_right z]
        exact fun _ => continuous_const
      · exact fun _ _ => continuous_const
    interval_cases j
    · exact k _ (fun t => quarter (rotated u t)) (fun _ => continuous_const.mul (rot _))
    · exact k _ _ rot
  constructor <;> intro x i <;> by_cases e : x 2 < -3
  · simp only [initial,fill,ite_eq_left e]; exact continuous_const
  · by_cases k : 3 < x 2
    · simp only [initial,fill,ite_eq_right e,ite_eq_left k]; exact continuous_const
    · simp only [initial,fill,ite_eq_right e,ite_eq_right k]; exact src.1 x i
  · simp only [initial,fill,ite_eq_left e]; exact continuous_const
  · by_cases k : 3 < x 2
    · simp only [initial,fill,ite_eq_right e,ite_eq_left k]; exact continuous_const
    · simp only [initial,fill,ite_eq_right e,ite_eq_right k]; exact src.2 x i

def history (h : ℝ) (D : ℕ) (u l r : UniformCell2) (a b s : Bool) (t : ℝ) :=
  logAt D s (scene h D u (rotated u t) l r a b)

theorem continuous_history (h : ℝ) (D : ℕ) (u l r : UniformCell2) (a b s : Bool) :
    Continuous (history h D u l r a b s) := by
  apply continuous_pi
  intro n
  have e := run_path h (start h D u l r a b 0 (by decide)) (start h D u l r a b 1 le_rfl) n
  exact (continuous_pi (e.1 (spot D s))).prodMk (continuous_pi (e.2 (spot D s)))

/-- If a continuous local pointer shows opposite signs for the two controls,
there is an intermediate equal-strength preparation at which it ties. -/
theorem tie (h : ℝ) (D : ℕ) (u l r : UniformCell2) (a b s : Bool)
    (P : Log → ℝ) (hp : Continuous P)
    (lo : P (logAt D s (scene h D u u l r a b)) < 0)
    (hi : 0 < P (logAt D s (scene h D u (partner u) l r a b))) :
    ∃ t, t ∈ Set.Ioo 0 (Real.pi/2) ∧ Angles.size (rotated u t) = Angles.size u ∧
      P (history h D u l r a b s t) = 0 := by
  let f := P ∘ history h D u l r a b s
  have p : f 0 < 0 := by simpa only [f,Function.comp_apply,history,(ends u).1] using lo
  have q : 0 < f (Real.pi/2) := by simpa only [f,Function.comp_apply,history,(ends u).2] using hi
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc Real.pi_div_two_pos.le
    (hp.comp (continuous_history h D u l r a b s)).continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f (Real.pi/2)) from ⟨p.le,q.le⟩)
  change f t = 0 at e
  exact ⟨t,⟨ht.1.lt_of_ne (fun k => p.ne (k.symm ▸ e)),
    ht.2.lt_of_ne (fun k => q.ne (k ▸ e.symm))⟩,strength u t,e⟩

/-- A local spin comparison built from the two existing complementary
readings at one time. The reference spin belongs to the detector. -/
def contrast (axis : UniformCell2) (n : ℕ) (H : Log) : ℝ :=
  let v := Receiver.transverse (H n).1
  Complex.normSq (Exchange.det axis v) - Complex.normSq (Optics.overlap axis v)

theorem contrast_continuous (axis : UniformCell2) (n : ℕ) :
    Continuous (contrast axis n) := by
  unfold contrast Exchange.det Optics.overlap Receiver.transverse
  simp only [Complex.normSq_apply]
  fun_prop

/-- For any fixed measurement layer and reference, the expected two
control signs fail or the channels tie somewhere along the same turn. -/
theorem station_alternatives (h : ℝ) (D : ℕ) (u l r : UniformCell2) (a b s : Bool)
    (axis : UniformCell2) (n : ℕ) :
    let F := fun v => contrast axis n (logAt D s (scene h D u v l r a b))
    0 ≤ F u ∨ F (partner u) ≤ 0 ∨
    ∃ t, t ∈ Set.Ioo 0 (Real.pi/2) ∧ Angles.size (rotated u t) = Angles.size u ∧
      F (rotated u t) = 0 := by
  intro F
  rcases le_or_gt 0 (F u) with failed|lo
  · exact Or.inl failed
  rcases le_or_gt (F (partner u)) 0 with failed|hi
  · exact Or.inr (Or.inl failed)
  exact Or.inr (Or.inr (tie h D u l r a b s _ (contrast_continuous axis n) lo hi))

end C19Bell.Point.Turn
