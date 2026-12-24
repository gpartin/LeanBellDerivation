import LeanBellDerivation.UniqueReadout

/-! Exactly what is forced if the only input is the single word
produced by the two existing transverse corner operations? -/
noncomputable section
namespace C19Bell.CommonTurn
open OneWord (Coeff entry)
open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Pauli.Action (lift2)
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Heisenberg
open CornerPair (pair)

theorem whole_word (t : ℝ) (a : Fin 3) (u v : UniformCell2) (w : CubicalCell8) :
    pair (spin t a u) (spin t a v) w = pair u v w := by
  have trig (x : ℂ) : Complex.sin x ^ 2 = 1 - Complex.cos x ^ 2 :=
    eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq x)
  have d : Exchange.det (spin t a u) (spin t a v) = Exchange.det u v := by
    fin_cases a <;> simp [Exchange.det,components] <;>
      ring_nf <;> norm_num [trig,Complex.I_sq] <;> ring
  rw [CornerPair.amplitude,CornerPair.amplitude,d]

/-- Changing the spin frame before reading gives the common turn
of the two output indices. The definition specifies no output shape. -/
def compatible (R : CubicalCell8 → Coeff) : Prop :=
  ∀ t a u v w, R (pair (spin t a u) (spin t a v) w) = turn t a (R (pair u v w))

theorem existing : compatible entry := by
  intro t a u v w
  rw [whole_word]
  let P := pair u v w
  have e : entry P = P 6 • J := by
    obtain ⟨i,j,k,l⟩ := OneWord.entries P
    funext m n
    fin_cases m <;> fin_cases n <;> simp [J,i,j,k,l]
  change entry P = turn t a (entry P)
  rw [e,stays]

/-- No linearity, scale, phase, exchange or normalization assumed. -/
theorem only_shape {R : CubicalCell8 → Coeff} (ok : compatible R)
    (u v : UniformCell2) (w : CubicalCell8) :
    let T := R (pair u v w)
    T = 0 ∨ Origin.singlet T := by
  apply (invariant_iff _).mp
  intro t a
  refine ⟨1,?_⟩
  rw [one_smul,← ok,whole_word]

private theorem recover (u : C3) (z : u 2 = 0) : lift2 ![u 0,u 1] = u := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact z.symm

/-- On every pair of layers in the exact two-mode example, any
compatible reading of just that word is zero or has the singlet form.
The actual reader is nonzero on the launch with unequal energies. -/
theorem native_word {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    let f := Unequal.path h k l 1 1
    FreelyEvolves h f ∧ compatible entry ∧ Origin.singlet (entry (OneWord.output h k l w)) ∧
    ∀ (R : CubicalCell8 → Coeff), compatible R → ∀ m n x,
      let T := R (OneWord.localWord (f m) (f n) x w)
      T = 0 ∨ Origin.singlet T := by
  intro f
  have a := Origin.verdict hh ne w hw
  refine ⟨a.1,existing,a.2.2.1,?_⟩
  intro R ok m n x
  have t : Arrival.transverse (Unequal.field k l 1 1) := fun _ => ⟨rfl,rfl,rfl⟩
  have p : Arrival.transverse (Unequal.before h k l 1 1) := by
    intro y
    obtain ⟨_,_,i,j,b⟩ := Arrival.plane t y
    simp [Unequal.before,i,j,b,(t y).1,(t y).2.1,(t y).2.2,Unequal.speed]
  have z := Arrival.invariant (show FreelyEvolves h f from a.1) p t
  have r := only_shape ok ![(f m).psi x 0,(f m).psi x 1] ![(f n).psi x 0,(f n).psi x 1] w
  unfold CornerPair.pair at r
  rw [recover _ (z m x).1,recover _ (z n x).1] at r
  exact r

end C19Bell.CommonTurn
