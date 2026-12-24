import LeanBellDerivation.Unequal

/-! One pair, one history, one corner word. A two-direction exterior
coordinate does not by itself specify the physical two-body state. -/
noncomputable section
namespace C19Bell.OneWord
open LeanDirac (CubicalCell8 LatticeMomentum UniformCell2)
open LeanEinstein.Stage1 C19Born C19Heisenberg SpinDimension Unequal

/-- For complete inputs at a common momentum, this characterizes the
nonzero algebraic singlet in terms of the original eight-entry words. -/
theorem sector_pair (c : Bool) (k : LatticeMomentum) (x y : CubicalCell8)
    (hx : x ∈ copySpace c) (ex : shell8 k x) (hy : y ∈ copySpace c) (ey : shell8 k y)
    (nx : x ≠ 0) (w : CubicalCell8) (hw : w 0 = 1) :
    ∃ u v, mode c k u = x ∧ mode c k v = y ∧
      let W := CornerPair.pair u v w
      (W 6 = 0 ↔ ∃ z : ℂ, y = z • x) ∧
      (W 6 ≠ 0 → ∀ p q, expand c c k k (unit W) ≠ Whole.product p q) := by
  obtain ⟨u,v,a,b,_,_,dep,_⟩ := CornerPair.full_sector c k x y hx ex hy ey nx
  refine ⟨u,v,a,b,?_⟩
  intro W
  refine ⟨?_,fun e => nonproduct W e c c k k⟩
  rw [← dep,CornerPair.zero_iff]
  simp [W,CornerPair.amplitude,hw]

/-- Extract the two layers from one and the same two-mode history. -/
def output (h : ℝ) (k l : LatticeMomentum) (w : CubicalCell8) :=
  let f := path h k l 1 1
  localWord (f 1) (f 2) 0 w

theorem one_history {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (c d : Bool)
    (w : CubicalCell8) (hw : w 0 = 1) :
    let f := path h k l 1 1
    let W := output h k l w
    let p := W 6 / (‖W 6‖ : ℂ)
    FreelyEvolves h f ∧
    (∀ s copy, let m := if s then k else l
               let z := LeanDirac.canonicalSpectralMomentumReadout LeanDirac.chi0
                 (shellEnergy m) m (Crossing.channel h f s)
               shell4 m z ∧ C19Pauli.embed copy z ≠ 0 ∧ shell8 m (C19Pauli.embed copy z)) ∧
    W 6 = factor h k l ∧ W 6 ≠ 0 ∧
    ‖p‖ = 1 ∧ unit W 0 0 = 0 ∧ unit W 0 1 = p / Real.sqrt 2 ∧
    unit W 1 0 = -(p / Real.sqrt 2) ∧ unit W 1 1 = 0 ∧
    expand c d k l (unit W) = Crossing.target c d k l (W 6 / (length W : ℂ)) ∧
    (∀ u v, expand c d k l (unit W) ≠ Whole.product u v) := by
  intro f W p
  have val : W 6 = factor h k l := (value (f 1) (f 2) 0 w hw).trans (record h k l)
  have nw : W 6 ≠ 0 := by rw [val]; exact nonzero hh ne
  obtain ⟨a,b,g,i,j⟩ := normalized W nw
  exact ⟨live h k l 1 1,fun s copy => (inputs hh k l s copy).2,val,nw,a,b,g,i,j,
    full W c d k l,nonproduct W nw c d k l⟩

/-- The two energies can differ at arbitrarily small nonzero momenta.
This is a launch example, not a calibrated energy. -/
theorem example_pair (t : ℝ) (ht : 0 < t) :
    shellEnergy ![t,0,0] ≠ shellEnergy ![-2*t,0,0] := by
  intro eq
  have p := shell_square ![t,0,0]
  rw [eq,shell_square] at p
  simp [mul_pow,LeanDirac.c19_continuum_speed_square] at p
  nlinarith [sq_pos_of_pos ht]

/-- Remove the joint dynamics from the second sample while retaining
the summed readings of isolated launches. Every spin coefficient agrees.
The extra native term itself is nonzero for a positive step. -/
theorem control {h : ℝ} (hh : 0 < h) (k l : LatticeMomentum)
    (w : CubicalCell8) (hw : w 0 = 1) :
    let f := path h k l 1 1
    let v := separateSum h k l
    (f 2).psi 0 ≠ v ∧
    entry (output h k l w) = entry (Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits v w)) := by
  intro f isolated
  constructor
  · intro e
    have a := congrFun e 0
    change (path h k l 1 1 2).psi 0 0 = separateSum h k l 0 at a
    rw [extra] at a
    have nz := Complex.ofReal_ne_zero.mpr hh.ne'
    simp [separateSum,field,at_zero,nz] at a
  · let W := output h k l w
    let V := Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits isolated w)
    have eq : W 6 = V 6 := by
      change localWord (f 1) (f 2) 0 w 6 =
        Creation.raiseBits ((f 1).psi 0) (Creation.raiseBits isolated w) 6
      rw [value _ _ _ _ hw,CornerPair.components]
      change Arrival.memory (f 1) (f 2) 0 =
        LeanEinstein.V37Substrate.wedge ((f 1).psi 0) isolated 0 * w 0
      rw [hw,mul_one]
      exact no_extra_area h k l
    obtain ⟨a,b,g,i⟩ := entries W
    obtain ⟨j,m,n,r⟩ := entries V
    change entry W = entry V
    funext s t
    fin_cases s <;> fin_cases t <;> simp [a,b,g,i,j,m,n,r,eq]

end C19Bell.OneWord
