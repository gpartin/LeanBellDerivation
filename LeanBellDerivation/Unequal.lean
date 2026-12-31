import LeanBellDerivation.OneWord

/-! The existing corner memory in one actual free run, without the
equal-energy restriction. The two initial components are unit up at k
and unit down at l. No projection is applied to later layers. -/
noncomputable section
namespace C19Bell.Unequal
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Heisenberg
open LeanDirac (LatticeMomentum cubicLatticeCharacter c19TransportSymbol
  canonicalSpectralMomentumReadout nativePhaseOfFrequencyAmplitudes)
open Stage1Native Stage1Native.SharedAction
open SingletCoefficients (up down)
open Complex (I)

def field (k l : LatticeMomentum) (a b : ℂ) : C19Born.Field :=
  ⟨fun x => ![a * cubicLatticeCharacter k x,b * cubicLatticeCharacter l x,0],
   fun _ => ![0,0,19]⟩

def speed (k l : LatticeMomentum) (a b : ℂ) (x : Site) : C3 :=
  ![-I * shellEnergy k * (field k l a b).psi x 0,
    -I * shellEnergy l * (field k l a b).psi x 1,0]

def before (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) : C19Born.Field :=
  let q := field k l a b
  ⟨fun x j => q.psi x j - (h:ℂ)*speed k l a b x j - (h:ℂ)^2/2 * gradP q x j,
   fun x j => q.chi x j - (h:ℂ)^2/2 * gradC q x j⟩

def path (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) :=
  run h (before h k l a b) (field k l a b)

theorem live (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) :
    FreelyEvolves h (path h k l a b) := free _ _ _

theorem nextP (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) (x : Site) (i : Fin 3) :
    (path h k l a b 2).psi x i =
      (field k l a b).psi x i + (h:ℂ)*speed k l a b x i -
      (h:ℂ)^2/2 * gradP (field k l a b) x i := by
  rw [unique_step (live h k l a b 0) (next_step h _ _)]
  simp only [path,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,C19Born.next,advance,before]
  ring

theorem initial {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum) (a b : ℂ) (x : Site) :
    Crossing.velocity h (path h k l a b) x = speed k l a b x ∧
    (path h k l a b 2).chi x = (path h k l a b 0).chi x := by
  constructor
  · funext i
    rw [Crossing.velocity,nextP]
    have nz := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [path,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,before]
    field_simp
    ring
  · funext i
    simp only [path,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,C19Born.next,advance,before]
    ring

theorem at_zero (k : LatticeMomentum) : cubicLatticeCharacter k 0 = 1 := by
  simp [cubicLatticeCharacter,LeanDirac.latticePhase]

/-- Verify all four Dirac entries using the measured centered derivative,
then the whole cubical embedding, in either copy. -/
theorem inputs {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum) (s c : Bool) :
    let m := if s then k else l
    let z := canonicalSpectralMomentumReadout LeanDirac.chi0 (shellEnergy m) m
      (Crossing.channel h (path h k l 1 1) s)
    z = spinor m (if s then up else down) ∧ SpinDimension.shell4 m z ∧
      C19Pauli.embed c z ≠ 0 ∧ SpinDimension.shell8 m (C19Pauli.embed c z) := by
  intro m z
  let v := if s then up else down
  have eq : Crossing.channel h (path h k l 1 1) s =
      nativePhaseOfFrequencyAmplitudes (shellEnergy m) v (fun _ => 0) := by
    have p := (initial hh k l 1 1 0).1
    cases s <;> apply Prod.ext <;> funext i <;>
      simp [Crossing.channel,m,v,nativePhaseOfFrequencyAmplitudes,p,speed,
        show path h k l 1 1 1 = field k l 1 1 from rfl,field,at_zero]
  have ze : z = spinor m v := by unfold z; rw [eq]; rfl
  have vn : v ≠ 0 := by
    intro e
    cases s
    · simpa [v,down] using congrFun e 1
    · simpa [v,up] using congrFun e 0
  rw [ze]
  exact ⟨rfl,(SpinDimension.complete _ _).mpr ⟨_,rfl⟩,Whole.nonzero c m vn,
    ((SpinDimension.characterize c m _).mp ⟨v,rfl⟩).2⟩

theorem area (k l : LatticeMomentum) (a b : ℂ) (x : Site) :
    areaLap (field k l a b) x =
      ![0, ((c19TransportSymbol k : ℂ)/2) * ((-19*a)*cubicLatticeCharacter k x),
           ((c19TransportSymbol l : ℂ)/2) * ((-19*b)*cubicLatticeCharacter l x)] := by
  funext i
  fin_cases i
  · simp [areaLap,lap,scalarC19Laplacian,LeanEinstein.Stage1.InfiniteDynamics.W,field,wedge]
  · simpa [areaLap,lap,LeanEinstein.Stage1.InfiniteDynamics.W,field,wedge,mul_assoc] using Crossing.spectral k (-19*a) x
  · simpa [areaLap,lap,LeanEinstein.Stage1.InfiniteDynamics.W,field,wedge,mul_assoc] using Crossing.spectral l (-19*b) x

theorem kick (k l : LatticeMomentum) (a b : ℂ) :
    gradP (field k l a b) 0 =
      ![((361:ℂ) + Crossing.power a b + c19TransportSymbol k)*a,
        ((361:ℂ) + Crossing.power a b + c19TransportSymbol l)*b,0] := by
  rw [gradP,LeanEinstein.Stage1.InfiniteDynamics.matterGradient,area]
  funext j
  fin_cases j <;> norm_num [field,c3ScaleReal,c3Add,adj,density,
    Fin.sum_univ_succ,at_zero,Crossing.power,map_ofNat] <;> ring

/-- There is a genuine nonlinear cross term. Its direction is parallel
to the current local field, so it makes no contribution to this area. -/
theorem extra (h : ℝ) (k l : LatticeMomentum) :
    (path h k l 1 1 2).psi 0 =
      (path h k l 1 0 2).psi 0 + (path h k l 0 1 2).psi 0 -
        ((h:ℂ)^2 / 2) • (field k l 1 1).psi 0 := by
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,nextP,kick]
  fin_cases j <;> simp [field,speed,Crossing.power,at_zero] <;> ring

def separateSum (h : ℝ) (k l : LatticeMomentum) :=
  (path h k l 1 0 2).psi 0 + (path h k l 0 1 2).psi 0

theorem no_extra_area (h : ℝ) (k l : LatticeMomentum) :
    let f := path h k l 1 1
    Arrival.memory (f 1) (f 2) 0 = wedge ((f 1).psi 0) (separateSum h k l) 0 := by
  intro f
  change wedge ((field k l 1 1).psi 0) ((path h k l 1 1 2).psi 0) 0 =
    wedge ((field k l 1 1).psi 0) (separateSum h k l) 0
  rw [extra]
  simp only [wedge,separateSum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def factor (h : ℝ) (k l : LatticeMomentum) : ℂ :=
  I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) +
    (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l)

theorem record (h : ℝ) (k l : LatticeMomentum) :
    Arrival.memory (path h k l 1 1 1) (path h k l 1 1 2) 0 = factor h k l := by
  simp only [Arrival.memory,wedge,nextP,kick,show path h k l 1 1 1 = field k l 1 1 from rfl]
  simp [factor,field,at_zero,speed]
  ring

theorem nonzero {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) : factor h k l ≠ 0 := by
  have im : (factor h k l).im = h * (shellEnergy k - shellEnergy l) := by
    simp [factor,pow_two,Complex.mul_im,Complex.mul_re,div_eq_mul_inv]
  intro z
  rw [z,Complex.zero_im] at im
  exact mul_ne_zero hh.ne' (sub_ne_zero.mpr ne) im.symm

end C19Bell.Unequal
