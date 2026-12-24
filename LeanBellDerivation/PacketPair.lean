import LeanBellDerivation.JointModes
import LeanPauliDerivation.Native

/-! Full positive-energy packets at launch. Periodic initial data on the
infinite lattice. Only the centered initial velocity uses the free spectrum.
No spectral projection is performed on subsequent layers. -/
noncomputable section
namespace C19Bell.PacketPair
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open LeanDirac (PeriodicCubicMomentum UniformCell2 periodicQuantizedMomentum
  periodicQuantizedAddChar periodicCubicFourierBasis periodicPositiveNativePosition
  periodicPositiveNativeVelocity periodicScalarSynthesis)
open C19Pauli.Action (lift2)
open SpinDimension (shell4 shell8 copySpace characterize mode)
variable {L : ℕ} [NeZero L]
abbrev Data (L : ℕ) := PeriodicCubicMomentum L → UniformCell2

/-- Any desired position profile, including two disjointly supported
ones, may be prepared. This leaves no option to truncate the velocity. -/
theorem synthesize (p : LeanDirac.PeriodicCubicSite L → UniformCell2) :
    ∃ q : Data L, periodicPositiveNativePosition L q = p := by
  let B := periodicCubicFourierBasis L
  let q : Data L := fun m j => B.repr (fun x => p x j) (periodicQuantizedAddChar L m)
  refine ⟨q,?_⟩
  funext x j
  let E := Equiv.ofBijective _ (LeanDirac.periodic_quantized_add_char_bijective L)
  have r := congrFun (B.sum_repr (fun y => p y j)) x
  rw [Finset.sum_apply] at r
  change periodicScalarSynthesis L (fun m => q m j) x = _
  unfold periodicScalarSynthesis
  refine Eq.trans (Fintype.sum_equiv E _ _ ?_) r
  intro m
  simp only [Pi.smul_apply,smul_eq_mul,B,LeanDirac.periodic_cubic_fourier_basis_is_character]
  exact mul_comm _ _

theorem complete (q : Data L) (c : Bool) :
    C19Pauli.power Finset.univ (C19Pauli.modes q) = C19Pauli.charge q ∧
    ∀ m, let k := periodicQuantizedMomentum L m
         let z := C19Pauli.modes q m
         shell4 k z ∧ C19Pauli.embed c z ∈ copySpace c ∧ shell8 k (C19Pauli.embed c z) := by
  refine ⟨C19Pauli.native_power q,?_⟩
  intro m k z
  exact ⟨(SpinDimension.complete k z).mpr ⟨q m,rfl⟩,
    (characterize c k _).mp ⟨q m,rfl⟩⟩

def wrap (L : ℕ) (x : Site) : LeanDirac.PeriodicCubicSite L := fun i => (x i : ZMod L)

def present (q : Data L) : C19Born.Field :=
  ⟨fun x => lift2 (periodicPositiveNativePosition L q (wrap L x)), fun _ => Receiver.axial⟩

def speed (q : Data L) (x : Site) :=
  lift2 (periodicPositiveNativeVelocity L C19Pauli.energy q (wrap L x))

def past (h : ℝ) (q : Data L) : C19Born.Field :=
  ⟨fun x j => (present q).psi x j - (h:ℂ) * speed q x j -
      (h:ℂ)^2 / 2 * gradP (present q) x j,
   fun x j => (present q).chi x j - (h:ℂ)^2 / 2 * gradC (present q) x j⟩

def history (h : ℝ) (q r : Data L) := run h (past h (q+r)) (present (q+r))

theorem release {h : ℝ} (hh : 0 < h) (q r : Data L) :
    let f := history h q r
    FreelyEvolves h f ∧ f 1 = present (q+r) ∧
    ∀ x, Crossing.velocity h f x = speed (q+r) x ∧ (f 2).chi x = (f 0).chi x := by
  intro f
  have live : FreelyEvolves h f := free _ _ _
  refine ⟨live,rfl,?_⟩
  intro x
  have step : f 2 = C19Born.next h (past h (q+r)) (present (q+r)) := rfl
  have prev : f 0 = past h (q+r) := rfl
  have nz := Complex.ofReal_ne_zero.mpr hh.ne'
  constructor
  · funext j
    simp only [Crossing.velocity,step,prev,C19Born.next,advance,past]
    field_simp
    ring
  · funext j
    simp only [step,prev,C19Born.next,advance,past]
    ring

theorem together (q r : Data L) (x : LeanDirac.PeriodicCubicSite L) :
    periodicPositiveNativePosition L (q+r) x =
      periodicPositiveNativePosition L q x + periodicPositiveNativePosition L r x ∧
    periodicPositiveNativeVelocity L C19Pauli.energy (q+r) x =
      periodicPositiveNativeVelocity L C19Pauli.energy q x +
      periodicPositiveNativeVelocity L C19Pauli.energy r x := by
  constructor <;> funext j <;>
    simp [periodicPositiveNativePosition,periodicPositiveNativeVelocity,
      periodicScalarSynthesis,mul_add,Finset.sum_add_distrib]

/-- The actual action's transverse χ–Ψ area and that component of
its spatial difference. This does not set the other two components to zero. -/
theorem action_plane (h : ℝ) (q r : Data L) (n : ℕ) (x : Site) :
    let u := history h q r n
    Count.W u x 0 = 0 ∧ areaLap u x 0 = 0 := by
  have a : Arrival.transverse (present (q+r)) := fun _ => ⟨rfl,rfl,rfl⟩
  have b : Arrival.transverse (past h (q+r)) := by
    intro y
    obtain ⟨_,_,p,c,d⟩ := Arrival.plane a y
    simp [past,p,c,d,(a y).1,(a y).2.1,(a y).2.2,speed,lift2]
  have u := Arrival.plane (Arrival.invariant (f := history h q r) (free _ _ _) b a n) x
  exact ⟨u.1,u.2.1⟩

/-- Both specified position profiles, with positive integrated charges,
in one run. Distinct supports of position do not imply disjoint velocities. -/
theorem two_profiles {h : ℝ} (hh : 0 < h)
    {p v : LeanDirac.PeriodicCubicSite L → UniformCell2} (hp : p ≠ 0) (hv : v ≠ 0) :
    ∃ q r : Data L, periodicPositiveNativePosition L q = p ∧
      periodicPositiveNativePosition L r = v ∧ 0 < charge q ∧ 0 < charge r ∧
      FreelyEvolves h (history h q r) ∧
      ∀ x, (history h q r 1).psi x = lift2 (p (wrap L x) + v (wrap L x)) ∧
        Crossing.velocity h (history h q r) x = speed (q+r) x := by
  obtain ⟨q,rfl⟩ := synthesize p
  obtain ⟨r,rfl⟩ := synthesize v
  have pos (w : Data L) (ne : periodicPositiveNativePosition L w ≠ 0) : 0 < charge w := by
    apply charge_pos
    by_contra! z
    apply ne
    funext x i
    simp [periodicPositiveNativePosition,periodicScalarSynthesis,z]
  refine ⟨q,r,rfl,rfl,pos q hp,pos r hv,(release hh q r).1,?_⟩
  intro x
  refine ⟨?_,((release hh q r).2.2 x).1⟩
  rw [← (together q r _).1]
  rfl

end C19Bell.PacketPair
