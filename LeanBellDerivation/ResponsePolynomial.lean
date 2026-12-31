import LeanBellDerivation.SettingIndependence

/-! Dependence of the unrestricted V3.7 history on a real line through
its two initial layers. All components remain complex. -/
noncomputable section
namespace C19Bell.Repeated
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

def Poly (f : ℝ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ t : ℝ, p.eval (t : ℂ) = f t

namespace Poly
variable {f g : ℝ → ℂ}

theorem const (z : ℂ) : Poly (fun _ => z) :=
  ⟨Polynomial.C z, fun _ => Polynomial.eval_C⟩

theorem line : Poly (fun t : ℝ => (t : ℂ)) :=
  ⟨Polynomial.X, fun _ => Polynomial.eval_X⟩

theorem add (a : Poly f) (b : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q, fun t => by rw [Polynomial.eval_add,hp,hq]⟩

theorem sub (a : Poly f) (b : Poly g) : Poly (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p-q, fun t => by rw [Polynomial.eval_sub,hp,hq]⟩

theorem mul (a : Poly f) (b : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q, fun t => by rw [Polynomial.eval_mul,hp,hq]⟩

theorem pow (a : Poly f) (n : ℕ) : Poly (fun t => f t ^ n) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p^n, fun t => by rw [Polynomial.eval_pow,hp]⟩

theorem star (a : Poly f) : Poly (fun t => conj (f t)) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p.map (starRingEnd ℂ), fun t => ?_⟩
  dsimp only
  rw [Polynomial.eval_map, ← hp]
  simpa using (Polynomial.eval₂_hom (p := p) (starRingEnd ℂ) (t : ℂ))

theorem sum {ι : Type} [Fintype ι] {F : ℝ → ι → ℂ}
    (a : ∀ i, Poly (fun t => F t i)) : Poly (fun t => ∑ i, F t i) := by
  unfold Poly at a
  choose p hp using a
  exact ⟨∑ i, p i, fun t => by simp only [Polynomial.eval_finsetSum,hp]⟩

theorem finite_zeros (a : Poly f) (nz : f 1 ≠ 0) : Set.Finite {t | f t = 0} := by
  obtain ⟨p,hp⟩ := a
  have ne : p ≠ 0 := by
    intro eq
    apply nz
    rw [← hp,eq,Polynomial.eval_zero]
  have fin := (Polynomial.finite_setOfPred_isRoot ne).preimage
    (f := fun t : ℝ => (t : ℂ)) Complex.ofReal_injective.injOn
  exact fin.subset (fun t ht => (hp t).trans ht)

end Poly

def VectorPoly (v : ℝ → C3) := ∀ j, Poly (fun t => v t j)
def FieldPoly (q : ℝ → C19Born.Field) : Prop :=
  (∀ x, VectorPoly (fun t => (q t).psi x)) ∧ (∀ x, VectorPoly (fun t => (q t).chi x))

theorem density_poly {v : ℝ → C3} (a : VectorPoly v) :
    Poly (fun t => (density (v t) : ℂ)) := by
  simp only [density, Complex.ofReal_sum, ← Complex.mul_conj]
  exact Poly.sum (F := fun t j => v t j * conj (v t j)) fun j => (a j).mul (a j).star

theorem wedge_poly {v w : ℝ → C3} (a : VectorPoly v) (b : VectorPoly w) :
    VectorPoly (fun t => wedge (v t) (w t)) := by
  intro j
  fin_cases j <;> simp only [wedge] <;>
    exact ((a _).mul (b _)).sub ((a _).mul (b _))

theorem adj_poly {v w : ℝ → C3} (a : VectorPoly v) (b : VectorPoly w) :
    VectorPoly (fun t => adj (v t) (w t)) := by
  intro j
  fin_cases j <;> simp only [adj]
  · have neg : Poly (fun t => -conj (v t 1)) := by
      simpa only [zero_sub] using (Poly.const 0).sub (a 1).star
    exact (neg.mul (b 0)).sub ((a 2).star.mul (b 1))
  · exact ((a 0).star.mul (b 0)).sub ((a 2).star.mul (b 2))
  · exact ((a 0).star.mul (b 1)).add ((a 1).star.mul (b 2))

theorem lap_poly {v : ℝ → Site → C3} (a : ∀ x, VectorPoly (fun t => v t x)) (x : Site) :
    VectorPoly (fun t => lap (v t) x) := by
  intro j
  exact Poly.sum (F := fun t d => (c19Weight d : ℂ) *
    (v t x j - v t (infiniteGeometry.neighbor x d) j))
    fun d => (Poly.const _).mul ((a x j).sub (a _ j))

theorem forces {q : ℝ → C19Born.Field} (a : FieldPoly q) (x : Site) :
    VectorPoly (fun t => gradP (q t) x) ∧ VectorPoly (fun t => gradC (q t) x) := by
  have area : VectorPoly (fun t => areaLap (q t) x) :=
    lap_poly (v := fun t y => wedge ((q t).chi y) ((q t).psi y))
      (fun y => wedge_poly (a.2 y) (a.1 y)) x
  have pc := density_poly (a.2 x)
  have pp := density_poly (a.1 x)
  constructor
  · intro j
    simp only [gradP, c3Add, c3ScaleReal, Complex.ofReal_add]
    exact ((pc.add pp).mul (a.1 x j)).add
      ((Poly.const _).mul (adj_poly (a.2 x) area j))
  · intro j
    simp only [gradC, c3Add, c3ScaleReal, Complex.ofReal_add, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, div_eq_mul_inv]
    have radial := ((Poly.const ((3 : ℝ) : ℂ)).mul
      ((pc.sub (Poly.const (((19 : ℝ) : ℂ)^2))).pow 5)).mul
      (Poly.const ((((19 : ℝ) : ℂ)^8)⁻¹))
    exact ((pp.add radial).mul (a.2 x j)).add
      (((Poly.const _).mul (adj_poly (a.1 x) area j)).add
        ((Poly.const _).mul (lap_poly (v := fun t => (q t).chi) a.2 x j)))

theorem run_poly (h : ℝ) {p q : ℝ → C19Born.Field} (a : FieldPoly p) (b : FieldPoly q)
    (n : ℕ) : FieldPoly (fun t => run h (p t) (q t) n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact a
  | one => exact b
  | more n prev curr =>
    simp only [run, LeanEinstein.Stage1.InfiniteDynamics.evolve]
    constructor
    · intro x j
      exact (((Poly.const 2).mul (curr.1 x j)).sub (prev.1 x j)).sub
        ((Poly.const ((h:ℂ)^2)).mul ((forces curr x).1 j))
    · intro x j
      exact (((Poly.const 2).mul (curr.2 x j)).sub (prev.2 x j)).sub
        ((Poly.const ((h:ℂ)^2)).mul ((forces curr x).2 j))

end C19Bell.Repeated
