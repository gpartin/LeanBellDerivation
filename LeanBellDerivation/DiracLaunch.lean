import LeanBellDerivation.Crossing

/-! One launch with the centered velocity of both positive-frequency
modes. The outer history is always the full V3.7 recurrence. -/
noncomputable section
namespace C19Bell.Crossing
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Heisenberg
open LeanDirac (LatticeMomentum cubicLatticeCharacter UniformCell2 UniformTwoChannelPhase
  nativePhaseOfFrequencyAmplitudes canonicalSpectralMomentumReadout)
open Complex (I)
open SpinDimension (shell4 shell8 mode copySpace)
open SingletCoefficients (up down)

def back (h : ℝ) (k : LatticeMomentum) (a b : ℂ) : ℂ :=
  1 + I*h*shellEnergy k - (h:ℂ)^2/2 * stiffness k a b 19

def launch (h : ℝ) (k : LatticeMomentum) (a b : ℂ) : History :=
  let p := back h k a b
  run h (state k (p*a) (p*b) (19 - (h:ℂ)^2/2 * pull k a b 19 * 19)) (state k a b 19)

theorem free_pair (h : ℝ) (k : LatticeMomentum) (a b : ℂ) :
    FreelyEvolves h (launch h k a b) := free _ _ _

theorem second (h : ℝ) (k : LatticeMomentum) (a b : ℂ) :
    launch h k a b 2 =
      let t := 1 - I*h*shellEnergy k - (h:ℂ)^2/2 * stiffness k a b 19
      state k (t*a) (t*b) (19 - (h:ℂ)^2/2 * pull k a b 19 * 19) := by
  have m := update h k a b (back h k a b) 1
    (19 - (h:ℂ)^2/2 * pull k a b 19 * 19) 19
  simp only [one_mul,mul_one] at m
  unfold launch
  dsimp only
  simp only [run, LeanEinstein.Stage1.InfiniteDynamics.evolve]
  rw [m]
  unfold back
  congr 1 <;> ring

/-- The centered derivative is measured, not a separately evolved register. -/
def velocity (h : ℝ) (f : History) (x : Site) (i : Fin 3) :=
  ((f 2).psi x i - (f 0).psi x i) / (2*(h:ℂ))

theorem centered {h : ℝ} (hh : 0 < h) (k : LatticeMomentum) (a b : ℂ) (x : Site) :
    (∀ i, velocity h (launch h k a b) x i =
        -I * shellEnergy k * (launch h k a b 1).psi x i) ∧
    (launch h k a b 2).chi x = (launch h k a b 0).chi x := by
  constructor
  · intro i
    unfold velocity
    rw [second]
    have nh := Complex.ofReal_ne_zero.mpr hh.ne'
    fin_cases i <;> simp [launch,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,state,back] <;> field_simp <;> ring
  · rw [second]
    rfl

/-- Coefficients at the origin where both characters are 1. Use only
on a field with the two separated spectral channels proved below. -/
def channel (h : ℝ) (f : History) (s : Bool) : UniformTwoChannelPhase :=
  let i : Fin 3 := if s then 0 else 1
  let v := if s then up else down
  ((f 1).psi 0 i • v,velocity h f 0 i • v)

def momentum (k : LatticeMomentum) (s : Bool) := if s then k else -k
def input (a b : ℂ) (s : Bool) : UniformCell2 := if s then a • up else b • down

theorem launch_phase {h : ℝ} (hh : 0 < h) (k : LatticeMomentum) (a b : ℂ) (s : Bool) :
    channel h (launch h k a b) s =
      nativePhaseOfFrequencyAmplitudes (shellEnergy (momentum k s)) (input a b s) (fun _ => 0) := by
  have even : shellEnergy (-k) = shellEnergy k := by
    simp [shellEnergy, LeanDirac.tangentEnergy, LeanDirac.c19QuadraticSymbol]
  have c (m : LatticeMomentum) : cubicLatticeCharacter m 0 = 1 := by
    simp [cubicLatticeCharacter,LeanDirac.latticePhase]
  have p := (centered hh k a b 0).1
  have at1 : launch h k a b 1 = state k a b 19 := rfl
  cases s <;> apply Prod.ext <;> funext j <;>
    simp [channel,momentum,input,nativePhaseOfFrequencyAmplitudes,even,p,at1,state,c,mul_assoc]

def read4 (h : ℝ) (f : History) (k : LatticeMomentum) (s : Bool) :=
  canonicalSpectralMomentumReadout LeanDirac.chi0 (shellEnergy (momentum k s))
    (momentum k s) (channel h f s)

/-- Both spinors, including the lower components, from the SAME run.
Only an initial Dirac shell is asserted. -/
theorem complete_inputs {h : ℝ} (hh : 0 < h) (k : LatticeMomentum) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (s copy : Bool) :
    let m := momentum k s
    let z := read4 h (launch h k a b) k s
    z = spinor m (input a b s) ∧ shell4 m z ∧
      C19Pauli.embed copy z ≠ 0 ∧ C19Pauli.embed copy z ∈ copySpace copy ∧
      shell8 m (C19Pauli.embed copy z) := by
  intro m z
  have eq : z = spinor m (input a b s) := by
    unfold z read4
    rw [launch_phase hh]
    rfl
  have nz : input a b s ≠ 0 := by
    intro q
    cases s
    · exact hb (by simpa [input,down] using congrFun q 1)
    · exact ha (by simpa [input,up] using congrFun q 0)
  rw [eq]
  exact ⟨rfl,(SpinDimension.complete _ _).mpr ⟨_,rfl⟩,Whole.nonzero copy m nz,
    (SpinDimension.characterize copy m _).mp ⟨input a b s,rfl⟩⟩

/-- Induction on the full coupled recurrence. No prescribed clock,
time-periodicity or small amplitude hypothesis. -/
theorem common (h : ℝ) (k : LatticeMomentum) (a b : ℂ) (n : ℕ) :
    ∃ t z : ℂ, launch h k a b n = state k (t*a) (t*b) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨back h k a b,19 - (h:ℂ)^2/2 * pull k a b 19 * 19,rfl⟩
  | one => exact ⟨1,19,by rw [one_mul,one_mul]; rfl⟩
  | more n l r =>
    obtain ⟨p,y,L⟩ := l
    obtain ⟨q,z,R⟩ := r
    rw [unique_step (free_pair h k a b n) (next_step h _ _),L,R,update]
    exact ⟨_,_,rfl⟩

theorem no_ordered_area (h : ℝ) (k : LatticeMomentum) (a b : ℂ) (n m : ℕ) (x : Site) :
    Arrival.memory (launch h k a b n) (launch h k a b m) x = 0 := by
  obtain ⟨_,_,p⟩ := common h k a b n
  obtain ⟨_,_,q⟩ := common h k a b m
  rw [p,q]
  simp [Arrival.memory,wedge,state]
  ring

end C19Bell.Crossing
