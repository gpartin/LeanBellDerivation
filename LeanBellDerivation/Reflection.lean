import LeanBellDerivation.SingletCoefficients

/-! Reflection permutes native sites, leaving the component basis fixed.
Both source sites have z = 0. No relation between the two spinors is imposed. -/
noncomputable section
namespace C19Bell.Opposite
open LeanEinstein LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip)
open LeanDirac (UniformCell2)
open SharedCorner (flow seed)

def mirror (x : Site) : Site := fun j => if j = 2 then -x j else x j

private def swapZ : C19Neighbor → C19Neighbor :=
  ![0,1,2,3,5,4,6,7,8,9,11,10,13,12,15,14,17,16]

private def perm : Equiv.Perm C19Neighbor where
  toFun := swapZ
  invFun := swapZ
  left_inv := show ∀ d, swapZ (swapZ d) = d by decide
  right_inv := show ∀ d, swapZ (swapZ d) = d by decide

private theorem same_weight (d : C19Neighbor) : c19Weight (perm d) = c19Weight d := by
  have e : ∀ i, (swapZ i).val < 6 ↔ i.val < 6 := by decide
  change (if (swapZ d).val < 6 then (2:ℝ) else 1) = _
  simp only [e,c19Weight]

private theorem neighbor (x : Site) (d : C19Neighbor) :
    infiniteGeometry.neighbor (mirror x) (perm d) =
      mirror (infiniteGeometry.neighbor x d) := by
  have e : ∀ i j, c19Coord j (swapZ i) =
      if j = 2 then -c19Coord j i else c19Coord j i := by decide
  funext j
  change (if j = 2 then -x j else x j) + c19Coord j (swapZ d) =
    if j = 2 then -(x j + c19Coord j d) else x j + c19Coord j d
  rw [e]
  split <;> ring

private theorem lap_fixed (f : Site → C3) (hf : ∀ x, f (mirror x) = f x) (x : Site) :
    lap f (mirror x) = lap f x := by
  funext j
  unfold lap scalarC19Laplacian
  rw [← Equiv.sum_comp perm]
  simp only [same_weight,neighbor,hf]

def Fixed (p : C19Born.Field) := ∀ x, cell p (mirror x) = cell p x

private theorem preserve (h : ℝ) (p q : C19Born.Field) (a : Fixed p) (b : Fixed q) :
    Fixed (C19Born.next h p q) := by
  have P (x) := (Prod.mk.inj (b x)).1
  have C (x) := (Prod.mk.inj (b x)).2
  intro x
  have W : areaLap q (mirror x) = areaLap q x :=
    lap_fixed (fun y => wedge (q.chi y) (q.psi y)) (fun y => by rw [P,C]) x
  obtain ⟨l,r⟩ := Prod.mk.inj (a x)
  simp only [cell,C19Born.next,gradP,gradC,W,lap_fixed _ C x,l,r,P,C]

private theorem start (u v : UniformCell2) : Fixed (seed u v) := by
  have invol (x : Site) : mirror (mirror x) = x := by
    funext j
    simp only [mirror]
    split <;> simp
  intro x
  have test (y : Site) (e : mirror y = y) : mirror x = y ↔ x = y :=
    ⟨fun k => by rw [← invol x,k,e], fun k => by rw [k,e]⟩
  simp only [cell,seed,test (tip 8) (by decide),test (tip 1) (by decide)]

/-- Identical raw records at reflected locations, at all times, even
after nonlinear back-reaction. This does not assert a nonzero signal. -/
theorem reflected (h : ℝ) (u v : UniformCell2) (n : ℕ) : Fixed (flow h u v n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact start _ _
  | one => exact start _ _
  | more n l r => exact preserve h _ _ l r

theorem twin (h : ℝ) (u v : UniformCell2) (x : Site) (n : ℕ) :
    let f := flow h u v
    Arrival.memory (f n) (f (n+1)) (mirror x) = Arrival.memory (f n) (f (n+1)) x := by
  intro f
  unfold Arrival.memory
  rw [(Prod.mk.inj (reflected h u v n x)).1,(Prod.mk.inj (reflected h u v (n+1) x)).1]

end C19Bell.Opposite
