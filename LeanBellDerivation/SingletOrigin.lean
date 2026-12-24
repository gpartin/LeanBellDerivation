import LeanBellDerivation.Origin

/-! Identify the contribution of the V3.7 forces to the time-area
scalar, and check it in the existing unequal-energy history. -/
noncomputable section
namespace C19Bell.Origin
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Heisenberg
open Stage1Native
open LeanDirac (CubicalCell8 LatticeMomentum c19TransportSymbol)
open OneWord (entry unit localWord output)
open Complex (I)

def drive (q : C19Born.Field) (x : Site) : ℂ :=
  wedge (q.psi x) (adj (q.chi x) (areaLap q x)) 0

/-- No restriction to plane waves, axial χ, or an early-time expansion.
The density part of the local force cancels exactly in the area. -/
theorem balance {h : ℝ} {f : History} (hf : FreelyEvolves h f) (n : ℕ) (x : Site) :
    Arrival.memory (f (n+1)) (f (n+2)) x =
      Arrival.memory (f n) (f (n+1)) x - (h:ℂ)^2 * (2/19^2) * drive (f (n+1)) x := by
  rw [unique_step (hf n) (next_step h _ _)]
  simp only [Arrival.memory,wedge,C19Born.next,advance,gradP,c3Add,c3ScaleReal,
    drive,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

theorem change_iff {h : ℝ} (hh : 0 < h) {f : History} (hf : FreelyEvolves h f)
    (n : ℕ) (x : Site) :
    Arrival.memory (f (n+1)) (f (n+2)) x ≠ Arrival.memory (f n) (f (n+1)) x ↔
      drive (f (n+1)) x ≠ 0 := by
  have nz : (h:ℂ)^2 * (2/19^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')) (by norm_num)
  rw [balance hf]
  simp [nz]

/-- The dynamics can supply the missing nonzero coefficient exactly
when this component of the existing spatial force turns the local Ψ.
This criterion only concerns the specified cubical reading. -/
theorem switch_on {h : ℝ} (hh : 0 < h) {f : History} (hf : FreelyEvolves h f)
    (n : ℕ) (x : Site) (w : CubicalCell8) (hw : w 0 = 1)
    (z : Arrival.memory (f n) (f (n+1)) x = 0) :
    singlet (entry (localWord (f (n+1)) (f (n+2)) x w)) ↔
      drive (f (n+1)) x ≠ 0 := by
  rw [after_iff,OneWord.value _ _ _ _ hw,← change_iff hh hf n x,z]

/-- Distinguish the spatial χ–Ψ wedge used by the action from a
two-time Ψ–Ψ wedge in the proof. Only the transverse component is zero. -/
theorem spatial (h : ℝ) (k l : LatticeMomentum) (a b : ℂ) (n : ℕ) (x : Site) :
    let q := Unequal.path h k l a b n
    Count.W q x 0 = 0 ∧ areaLap q x 0 = 0 := by
  have t : Arrival.transverse (Unequal.field k l a b) := fun _ => ⟨rfl,rfl,rfl⟩
  have p : Arrival.transverse (Unequal.before h k l a b) := by
    intro y
    obtain ⟨_,_,i,j,m⟩ := Arrival.plane t y
    simp [Unequal.before,i,j,m,(t y).1,(t y).2.1,(t y).2.2,Unequal.speed]
  exact ⟨(Arrival.plane (Arrival.invariant (Unequal.live h k l a b) p t n) x).1,
    (Arrival.plane (Arrival.invariant (Unequal.live h k l a b) p t n) x).2.1⟩

/-- The prepared layers, before the first forward update. -/
theorem prepared (h : ℝ) (k l : LatticeMomentum) :
    let f := Unequal.path h k l 1 1
    Arrival.memory (f 0) (f 1) 0 =
      I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) -
        (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l) := by
  intro f
  change Arrival.memory (Unequal.before h k l 1 1) (Unequal.field k l 1 1) 0 = _
  simp only [Arrival.memory,wedge,Unequal.before,Unequal.kick]
  simp [Unequal.field,Unequal.at_zero,Unequal.speed]
  ring

/-- Even before normalization the first forward step preserves the
size of the pair coefficient on this centered preparation. -/
theorem equal_size (h : ℝ) (k l : LatticeMomentum) :
    let f := Unequal.path h k l 1 1
    ‖Arrival.memory (f 0) (f 1) 0‖ = ‖Arrival.memory (f 1) (f 2) 0‖ := by
  intro f
  unfold f
  rw [prepared, Unequal.record]
  have eq : I * (h:ℂ) * ((shellEnergy k:ℂ) - shellEnergy l) -
      (h:ℂ)^2/2 * ((c19TransportSymbol k:ℂ) - c19TransportSymbol l) =
      -star (Unequal.factor h k l) := by
    simp [Unequal.factor]
    ring
  rw [eq,norm_neg,norm_star]

theorem initial_nonzero {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) :
    let f := Unequal.path h k l 1 1
    Arrival.memory (f 0) (f 1) 0 ≠ 0 := by
  intro f
  have im : (Arrival.memory (f 0) (f 1) 0).im = h * (shellEnergy k - shellEnergy l) := by
    unfold f
    rw [prepared]
    simp [pow_two,Complex.mul_im,Complex.mul_re,div_eq_mul_inv]
  intro z
  rw [z,Complex.zero_im] at im
  exact mul_ne_zero hh.ne' (sub_ne_zero.mpr ne) im.symm

/-- Contrast of the *uncontracted* products of the joint reading and
the summed isolated reading. All four changes are equal, not alternating. -/
theorem interaction_only (h : ℝ) (k l : LatticeMomentum) (i j : Fin 2) :
    let f := Unequal.path h k l 1 1
    ordered ((f 1).psi 0) ((f 2).psi 0) i j -
      ordered ((f 1).psi 0) (Unequal.separateSum h k l) i j = -(h:ℂ)^2 / 2 := by
  intro f
  unfold f ordered
  rw [Unequal.extra]
  change (Unequal.field k l 1 1).psi 0 (Fin.castAdd 1 i) * _ -
    (Unequal.field k l 1 1).psi 0 (Fin.castAdd 1 i) * _ = _
  fin_cases i <;> fin_cases j <;>
    simp [Unequal.field,Unequal.separateSum,Unequal.at_zero] <;> ring

/-- On the exact unequal-energy launch the normalized singlet ray
already exists in the prepared samples. Any later reading on the same
site or elsewhere either vanishes or has precisely that same ray. -/
theorem verdict {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    let f := Unequal.path h k l 1 1
    let first := localWord (f 0) (f 1) 0 w
    let second := output h k l w
    FreelyEvolves h f ∧
    singlet (entry first) ∧ singlet (entry second) ∧
    sameRay (unit first) (unit second) ∧
    (∀ m n x, ¬ singlet (ordered ((f m).psi x) ((f n).psi x))) ∧
    (∀ m n x, let W := localWord (f m) (f n) x w
              entry W = 0 ∨ sameRay (unit first) (unit W)) ∧
    (f 2).psi 0 ≠ Unequal.separateSum h k l ∧
    entry second = entry (Creation.raiseBits ((f 1).psi 0)
      (Creation.raiseBits (Unequal.separateSum h k l) w)) := by
  intro f first second
  have a : first 6 ≠ 0 := by
    unfold first
    rw [OneWord.value _ _ _ _ hw]
    exact initial_nonzero hh ne
  have b : second 6 ≠ 0 := by
    unfold second output
    rw [OneWord.value _ _ _ _ hw,Unequal.record]
    exact Unequal.nonzero hh ne
  refine ⟨Unequal.live h k l 1 1,(after_iff _).mpr a,(after_iff _).mpr b,
    common_shape _ _ a b,?_,?_,OneWord.control hh k l w hw⟩
  · intro m n x
    simpa only [one_mul] using before ((f m).psi x) ((f n).psi x) 1
  intro m n x W
  by_cases e : W 6 = 0
  · left
    obtain ⟨u,v,y,z⟩ := OneWord.entries W
    funext i j
    fin_cases i <;> fin_cases j <;> simp [u,v,y,z,e]
  exact Or.inr (common_shape _ _ a e)

end C19Bell.Origin
