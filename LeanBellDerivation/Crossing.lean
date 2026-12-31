import LeanBellDerivation.StationOutputs
import LeanDirac.FinitePeriodicTangent

/-! Two counterpropagating inputs in one native field. All formulas
below are derived restrictions of the infinite C19 step. -/
noncomputable section
namespace C19Bell.Crossing
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born
open Stage1Native Stage1Native.SharedAction
open LeanDirac (LatticeMomentum cubicLatticeCharacter c19TransportSymbol)
open scoped ComplexConjugate

local notation "e" => cubicLatticeCharacter

theorem even_symbol (k : LatticeMomentum) :
    c19TransportSymbol (-k) = c19TransportSymbol k := by
  have r (d : C19Neighbor) : LeanDirac.c19Character (-k) d =
      star (LeanDirac.c19Character k d) := by
    rw [← LeanDirac.c19_character_reverse_conj]
    unfold LeanDirac.c19Character
    rw [LeanDirac.c19_phase_angle_reverse]
    simp [LeanDirac.c19PhaseAngle, Finset.sum_neg_distrib]
  apply Complex.ofReal_injective
  rw [← LeanDirac.c19_complex_difference_is_transport_symbol,
    ← LeanDirac.c19_complex_difference_is_transport_symbol]
  simp_rw [r,LeanDirac.c19_conjugate_difference_sum]

theorem spectral (k : LatticeMomentum) (c : ℂ) (x : Site) :
    scalarC19Laplacian infiniteGeometry (fun y => c * e k y) x =
      ((c19TransportSymbol k : ℂ)/2) * (c * e k x) := by
  rw [← LeanDirac.c19_complex_difference_is_transport_symbol, mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
      Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have h : infiniteGeometry.neighbor x d = LeanDirac.infiniteC19Neighbor x d := rfl
  dsimp only
  rw [h,LeanDirac.cubic_character_neighbor]
  change (LeanDirac.c19Weight d : ℂ) * _ = _
  ring

def state (k : LatticeMomentum) (a b z : ℂ) : C19Born.Field :=
  ⟨fun x => ![a * e k x, b * e (-k) x, 0], fun _ => ![0,0,z]⟩

theorem weights (k : LatticeMomentum) (a b z : ℂ) (x : Site) :
    density ((state k a b z).psi x) = Complex.normSq a + Complex.normSq b ∧
    density ((state k a b z).chi x) = Complex.normSq z := by
  simp [density,state,Fin.sum_univ_succ,Complex.normSq_mul,LeanDirac.cubic_character_normSq_one]

theorem area (k : LatticeMomentum) (a b z : ℂ) (x : Site) :
    areaLap (state k a b z) x =
      ![0, ((c19TransportSymbol k : ℂ)/2) * ((-z*a)*e k x),
           ((c19TransportSymbol k : ℂ)/2) * ((-z*b)*e (-k) x)] := by
  funext i
  fin_cases i
  · simp [areaLap,lap,scalarC19Laplacian,LeanEinstein.Stage1.InfiniteDynamics.W,state,wedge]
  · simpa [areaLap,lap,LeanEinstein.Stage1.InfiniteDynamics.W,state,wedge, mul_assoc] using spectral k (-z*a) x
  · simpa [areaLap,lap,LeanEinstein.Stage1.InfiniteDynamics.W,state,wedge, mul_assoc,even_symbol] using spectral (-k) (-z*b) x

def power (a b : ℂ) := Complex.normSq a + Complex.normSq b
def boost (k : LatticeMomentum) : ℝ := 1 + c19TransportSymbol k / 19^2
def stiffness (k : LatticeMomentum) (a b z : ℂ) : ℝ :=
  power a b + boost k * Complex.normSq z
def pull (k : LatticeMomentum) (a b z : ℂ) : ℝ :=
  boost k * power a b + 3*(Complex.normSq z - 19^2)^5/19^8

theorem matter (k : LatticeMomentum) (a b z : ℂ) (x : Site) :
    gradP (state k a b z) x =
      c3ScaleReal (stiffness k a b z) ((state k a b z).psi x) := by
  rw [gradP, LeanEinstein.Stage1.InfiniteDynamics.matterGradient, (weights k a b z x).1, (weights k a b z x).2, area]
  funext j
  fin_cases j <;> simp [c3Add,c3ScaleReal,adj,state,stiffness,power,boost]
  all_goals rw [← Complex.mul_conj z]; ring

theorem substrate (k : LatticeMomentum) (a b z : ℂ) (x : Site) :
    gradC (state k a b z) x =
      c3ScaleReal (pull k a b z) ((state k a b z).chi x) := by
  have l : lap (state k a b z).chi x = 0 := by
    funext i
    simp [lap,scalarC19Laplacian,state]
  rw [gradC,LeanEinstein.Stage1.InfiniteDynamics.regulatorGradient,(weights k a b z x).1,(weights k a b z x).2,area,l]
  funext j
  fin_cases j <;> simp [c3Add,c3ScaleReal,adj,state,pull,power,boost]
  have p (m : LatticeMomentum) : e m x * conj (e m x) = 1 := by
    rw [Complex.mul_conj,LeanDirac.cubic_character_normSq_one,Complex.ofReal_one]
  rw [← Complex.mul_conj a,← Complex.mul_conj b]
  linear_combination
    ((c19TransportSymbol k : ℂ)/19^2 * z * conj a * a) * p k +
    ((c19TransportSymbol k : ℂ)/19^2 * z * conj b * b) * p (-k)

/-- Both spin components receive the same multiplier, with χ determined
by both amplitudes. Neither is held fixed after initialization. -/
theorem update (h : ℝ) (k : LatticeMomentum) (a b p q y z : ℂ) :
    C19Born.next h (state k (p*a) (p*b) y) (state k (q*a) (q*b) z) =
      let t := 2*q - p - (h:ℂ)^2 * stiffness k (q*a) (q*b) z * q
      state k (t*a) (t*b) (2*z - y - (h:ℂ)^2 * pull k (q*a) (q*b) z * z) := by
  apply (State.mk.injEq ..).mpr
  constructor
  · funext x j
    simp only [advance,matter,c3ScaleReal]
    fin_cases j <;> simp [state] <;> ring
  · funext x j
    simp only [advance,substrate,c3ScaleReal]
    fin_cases j <;> simp [state]
    ring

theorem response (k : LatticeMomentum) (a b z : ℂ) (hb : b ≠ 0) :
    stiffness k a 0 z < stiffness k a b z ∧ pull k a 0 z < pull k a b z := by
  have pos : 0 < Complex.normSq b := (Complex.normSq_pos.mpr hb)
  have g : 0 < boost k := by
    unfold boost
    have := LeanDirac.c19_transport_symbol_nonnegative k
    positivity
  have e' : power a 0 < power a b := by simpa [power] using pos
  exact ⟨add_lt_add_left e' _,add_lt_add_left (mul_lt_mul_of_pos_left e' g) _⟩

end C19Bell.Crossing
