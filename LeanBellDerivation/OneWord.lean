import LeanBellDerivation.JointModes

/-! Contract a single cubical word. Both index orders are evaluated
on the same input. No target amplitudes are used in the contractions. -/
noncomputable section
namespace C19Bell.OneWord
open LeanDirac (CubicalCell8 LatticeMomentum cubicalBoundaryAxis UniformCell2)
open SpinDimension (mode)
open SingletCoefficients (up down)
open LeanEinstein.Stage1 C19Born

abbrev Coeff := Fin 2 → Fin 2 → ℂ

def entry (w : CubicalCell8) (i j : Fin 2) : ℂ :=
  cubicalBoundaryAxis (Fin.castAdd 1 j)
    (cubicalBoundaryAxis (Fin.castAdd 1 i) w) 0

theorem diagonal (w : CubicalCell8) (i : Fin 2) : entry w i i = 0 := by
  unfold entry
  rw [(Bits.address _ _).2.1]
  rfl

theorem reversal (w : CubicalCell8) (i j : Fin 2) : entry w j i = -entry w i j := by
  exact congrFun (eq_neg_iff_add_eq_zero.mpr
    (Bits.relations (Fin.castAdd 1 i) (Fin.castAdd 1 j) w).2.1) 0

/-- An important control. This identity knows nothing of the dynamics. -/
theorem entries (w : CubicalCell8) :
    entry w 0 0 = 0 ∧ entry w 0 1 = w 6 ∧
    entry w 1 0 = -w 6 ∧ entry w 1 1 = 0 := by
  have e : entry w 0 1 = w 6 := by
    change (1:ℂ)*(1*w 6) = _
    ring
  exact ⟨diagonal w 0,e,(reversal w 0 1).trans (congrArg Neg.neg e),diagonal w 1⟩

def length (w : CubicalCell8) : ℝ :=
  Real.sqrt (∑ i, ∑ j, Complex.normSq (entry w i j))

def unit (w : CubicalCell8) : Coeff := fun i j => entry w i j / (length w : ℂ)

theorem size (w : CubicalCell8) : length w = Real.sqrt 2 * ‖w 6‖ := by
  obtain ⟨a,b,c,d⟩ := entries w
  simp only [length,Fin.sum_univ_two,a,b,c,d,norm_neg,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,add_zero,Complex.normSq_eq_norm_sq]
  rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (norm_nonneg _)]

/-- Exact normalized table up to the single phase of the original entry. -/
theorem normalized (w : CubicalCell8) (nz : w 6 ≠ 0) :
    let p := w 6 / (‖w 6‖ : ℂ)
    ‖p‖ = 1 ∧ unit w 0 0 = 0 ∧ unit w 0 1 = p / Real.sqrt 2 ∧
      unit w 1 0 = -(p / Real.sqrt 2) ∧ unit w 1 1 = 0 := by
  intro p
  obtain ⟨a,b,c,d⟩ := entries w
  have phase : ‖p‖ = 1 := by simp [p,nz]
  refine ⟨phase,?_,?_,?_,?_⟩ <;>
    simp [unit,p,a,b,c,d,size,mul_comm,div_eq_mul_inv,mul_assoc]

def basis (i : Fin 2) : UniformCell2 := ![up,down] i

/-- Ordinary tensor expansion in the two complete Dirac bases. -/
def expand (c d : Bool) (k l : LatticeMomentum) (T : Coeff) : Whole.Table :=
  fun x y => ∑ i, ∑ j, T i j * mode c k (basis i) x * mode d l (basis j) y

theorem full (w : CubicalCell8) (c d : Bool) (k l : LatticeMomentum) :
    expand c d k l (unit w) = Crossing.target c d k l (w 6 / (length w : ℂ)) := by
  obtain ⟨a,b,g,f⟩ := entries w
  funext x y
  simp [expand,Fin.sum_univ_two,unit,a,b,g,f,basis,Crossing.target]
  ring

theorem nonproduct (w : CubicalCell8) (nw : w 6 ≠ 0) (c d : Bool) (k l : LatticeMomentum)
    (u v : CubicalCell8) : expand c d k l (unit w) ≠ Whole.product u v := by
  have pos : 0 < length w := by rw [size]; exact mul_pos (by positivity) (norm_pos_iff.mpr nw)
  rw [full]
  exact Ne.symm (Crossing.not_two_local_words id id u v c d k l
    (div_ne_zero nw (Complex.ofReal_ne_zero.mpr pos.ne')))

/-- The old two-layer construction. Arbitrary spectator entries are allowed. -/
def localWord (p q : C19Born.Field) (x : Site) (w : CubicalCell8) :=
  Creation.raiseBits (p.psi x) (Creation.raiseBits (q.psi x) w)

theorem value (p q : C19Born.Field) (x : Site) (w : CubicalCell8) (hw : w 0 = 1) :
    localWord p q x w 6 = Arrival.memory p q x := by
  rw [localWord,CornerPair.native_memory,hw,mul_one]

theorem equal_energy_control (h : ℝ) (k : LatticeMomentum) (a b : ℂ)
    (x : Site) (m n : ℕ) (w : CubicalCell8) :
    let f := Crossing.launch h k a b
    length (localWord (f m) (f n) x w) = 0 := by
  intro f
  rw [size,localWord,CornerPair.native_memory]
  simp [f,Crossing.no_ordered_area]

end C19Bell.OneWord
