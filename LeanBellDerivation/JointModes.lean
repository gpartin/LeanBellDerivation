import LeanBellDerivation.DiracLaunch

/-! A comparison target only. No singlet state is used for initial data
or for evolution. Check all corner coordinates of both arms. -/
noncomputable section
namespace C19Bell.Crossing
open LeanDirac (CubicalCell8 CubicalCorner LatticeMomentum UniformCell2)
open SpinDimension (mode mode_injective)
open SingletCoefficients (up down)
open Whole (Table)

def minor (T : Table) (i j r s : CubicalCorner) :=
  T i r * T j s - T i s * T j r

theorem one_each (x y : CubicalCell8) (i j r s : CubicalCorner) :
    minor (Whole.product x y) i j r s = 0 := by
  unfold minor Whole.product
  ring

private theorem independent (c : Bool) (k : LatticeMomentum) :
    ∃ i j, mode c k up i * mode c k down j - mode c k down i * mode c k up j ≠ 0 := by
  have hu : up ≠ 0 := fun e => by simpa [up] using congrFun e 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Whole.nonzero c k hu)
  change mode c k up i ≠ 0 at hi
  by_contra! none
  have eq : mode c k up i • down = mode c k down i • up := by
    apply mode_injective c k
    rw [map_smul,map_smul]
    funext j
    exact sub_eq_zero.mp (none i j)
  exact hi (by simpa [up,down] using congrFun eq 1)

/-- The opposite-spin difference, with arbitrary nonzero normalization
and phase. Momenta and Dirac copies may differ between the two arms. -/
def target (c d : Bool) (k l : LatticeMomentum) (z : ℂ) : Table :=
  fun i j => z * (mode c k up i * mode d l down j - mode c k down i * mode d l up j)

theorem two_required (c d : Bool) (k l : LatticeMomentum) {z : ℂ} (hz : z ≠ 0) :
    ∃ i j r s, minor (target c d k l z) i j r s ≠ 0 := by
  obtain ⟨i,j,L⟩ := independent c k
  obtain ⟨r,s,R⟩ := independent d l
  refine ⟨i,j,r,s,?_⟩
  convert mul_ne_zero (pow_ne_zero 2 hz) (mul_ne_zero L R) using 1
  unfold minor target
  ring

/-- This only rules out reconstructing a joint singlet as one word
per arm multiplied together, even if both readers have full memory. -/
theorem not_two_local_words {α β : Type} (L : α → CubicalCell8) (R : β → CubicalCell8)
    (p : α) (q : β) (c d : Bool) (k l : LatticeMomentum) {z : ℂ} (hz : z ≠ 0) :
    Whole.product (L p) (R q) ≠ target c d k l z := by
  obtain ⟨i,j,r,s,neq⟩ := two_required c d k l hz
  intro eq
  apply neq
  rw [← eq,one_each]

open LeanEinstein.Stage1 C19Born

/-- Even the two-time alternating comparison, extended to different
observation sites and all component pairs, vanishes in this family.
No factorization assumption on the comparison itself. -/
theorem across_sites (h : ℝ) (k : LatticeMomentum) (a b : ℂ)
    (x y : Site) (i j : Fin 3) (m n : ℕ) :
    let f := launch h k a b
    (f m).psi x i * (f n).psi y j - (f n).psi x i * (f m).psi y j = 0 := by
  intro f
  obtain ⟨_,_,l⟩ := common h k a b m
  obtain ⟨_,_,r⟩ := common h k a b n
  unfold f
  rw [l,r]
  fin_cases i <;> fin_cases j <;> simp [state] <;> ring

end C19Bell.Crossing
