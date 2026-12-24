import LeanBellDerivation.SingleSinglet

/-! Attribution test. Use exactly the two samples that enter the existing
corner reader. Compare their ordered products before and after contraction. -/
noncomputable section
namespace C19Bell.Origin
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open LeanDirac (CubicalCell8)
open OneWord (Coeff entry localWord unit)

/-- Bookkeeping before either ordering is discarded. No new evolved field. -/
def ordered (u v : C3) : Coeff :=
  fun i j => u (Fin.castAdd 1 i) * v (Fin.castAdd 1 j)

def singlet (T : Coeff) : Prop :=
  T 0 0 = 0 ∧ T 1 1 = 0 ∧ T 0 1 ≠ 0 ∧ T 1 0 = -T 0 1

/-- No individual ordered product, even for arbitrarily interacting
samples and after rescaling, has the full nonzero singlet pattern. -/
theorem before (u v : C3) (z : ℂ) : ¬ singlet (fun i j => z * ordered u v i j) := by
  let T : Coeff := fun i j => z * ordered u v i j
  have minor : T 0 0 * T 1 1 = T 0 1 * T 1 0 := by unfold T ordered; ring
  intro e
  change singlet T at e
  obtain ⟨a,_,b,c⟩ := e
  rw [a,zero_mul,c] at minor
  exact mul_ne_zero b (neg_ne_zero.mpr b) minor.symm

/-- The subtraction here is a theorem about the existing cubical maps,
not the definition of the readout. -/
theorem trace (p q : C19Born.Field) (x : Site) (w : CubicalCell8) (hw : w 0 = 1) :
    let T := ordered (p.psi x) (q.psi x)
    ∀ i j, entry (localWord p q x w) i j = T i j - T j i := by
  intro T i j
  obtain ⟨a,b,c,d⟩ := OneWord.entries (localWord p q x w)
  rw [OneWord.value p q x w hw] at b c
  fin_cases i <;> fin_cases j
  · exact a.trans (sub_self _).symm
  · exact b
  · exact c.trans (neg_sub _ _)
  · exact d.trans (sub_self _).symm

theorem after_iff (W : CubicalCell8) : singlet (entry W) ↔ W 6 ≠ 0 := by
  obtain ⟨a,b,c,d⟩ := OneWord.entries W
  simp [singlet,a,b,c,d]

/-- Scale-free comparison of all four complex coefficients, retaining
relative phase. Equal cross-products mean a common overall factor. -/
def sameRay (X Y : Coeff) : Prop :=
  X 0 1 ≠ 0 ∧ Y 0 1 ≠ 0 ∧ ∀ i j, X i j * Y 0 1 = Y i j * X 0 1

theorem common_shape (W V : CubicalCell8) (a : W 6 ≠ 0) (b : V 6 ≠ 0) :
    sameRay (unit W) (unit V) := by
  obtain ⟨p,q,r,s⟩ := OneWord.entries W
  obtain ⟨i,j,k,l⟩ := OneWord.entries V
  have pos (u : CubicalCell8) (nz : u 6 ≠ 0) : 0 < OneWord.length u := by
    rw [OneWord.size]
    exact mul_pos (by positivity) (norm_pos_iff.mpr nz)
  refine ⟨div_ne_zero (q.symm ▸ a) (Complex.ofReal_ne_zero.mpr (pos W a).ne'),
    div_ne_zero (j.symm ▸ b) (Complex.ofReal_ne_zero.mpr (pos V b).ne'),?_⟩
  intro m n
  fin_cases m <;> fin_cases n <;> simp [OneWord.unit,p,q,r,s,i,j,k,l,mul_comm,neg_div]

/-- This includes any two times in the interacting run, any two times
in its isolated comparison, and any later Ψ–χ feedback. -/
theorem any_layers (p q r s : C19Born.Field) (x y : Site) (w : CubicalCell8)
    (hw : w 0 = 1) (a : Arrival.memory p q x ≠ 0) (b : Arrival.memory r s y ≠ 0) :
    sameRay (unit (localWord p q x w)) (unit (localWord r s y w)) :=
  common_shape _ _ (by rwa [OneWord.value p q x w hw]) (by rwa [OneWord.value r s y w hw])

end C19Bell.Origin
