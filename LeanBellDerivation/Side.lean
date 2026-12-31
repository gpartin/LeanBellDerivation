/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-LeanPool.
Authors: G. D. Partin
Adapted for standalone LeanBellDerivation from LeanPool #1511. See THIRD_PARTY_NOTICES.md.
-/

import LeanBellDerivation.Reflection

/-! Exact signed readings one site to either side of the original record.
The two paths to the second launch have weight 2 each. -/
noncomputable section
namespace C19Bell.Side
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip overlap)
open LeanDirac (UniformCell2)
open Arrival (memory)
open SharedCorner (flow seed silent vacant occupied second alone)

private abbrev atD (d : C19Neighbor) := Count.nb (tip 13) d

private theorem atD_ne_second (d : C19Neighbor) : atD d ≠ tip 1 := by
  fin_cases d <;> decide

private def routeWeight (d : C19Neighbor) : ℝ :=
  ∑ e : C19Neighbor, if Count.nb (atD d) e = tip 1 then c19Weight e else 0

private theorem weights : ∑ d : C19Neighbor, c19Weight d * routeWeight d = 4 := by
  have path (d : C19Neighbor) : routeWeight d =
      if d = 1 then 1 else if d = 10 then 2 else 0 := by
    let back : C19Neighbor → C19Neighbor := fun i => if i = 1 then 10 else 1
    have unique : ∀ i j, j ≠ back i → Count.nb (atD i) j ≠ tip 1 := by
      intro i
      fin_cases i <;> decide
    unfold routeWeight
    rw [Finset.sum_eq_single (back d)]
    · have check : ∀ i, Count.nb (atD i) (back i) = tip 1 ↔ i = 1 ∨ i = 10 := by decide
      simp only [check d]
      fin_cases d <;> norm_num [back,c19Weight]
    · intro j _ ne
      simp [unique d j ne]
    · simp
  simp only [path]
  norm_num [Fin.sum_univ_succ,c19Weight]

private theorem early (h : ℝ) (u v : UniformCell2) :
    (flow h u v 2).chi (tip 13) = Receiver.axial ∧
    (flow h u v 2).psi (tip 13) = Corner.times (2*(h:ℂ)^2) (Action.lift2 u) := by
  have z (a b : UniformCell2) : (seed a b).psi (tip 13) = 0 := by
    simp [seed,show tip 13 ≠ tip 8 by decide,show tip 13 ≠ tip 1 by decide]
  have a : ∀ d : C19Neighbor, infiniteGeometry.neighbor (tip 13) d = tip 8 ↔ d = 14 := by decide
  have b : ∀ d : C19Neighbor, infiniteGeometry.neighbor (tip 13) d ≠ tip 1 := by decide
  have force (j : Fin 3) : areaLap (seed u v) (tip 13) j =
      -wedge Receiver.axial (Action.lift2 u) j := by
    unfold areaLap lap scalarC19Laplacian
    unfold LeanEinstein.Stage1.InfiniteDynamics.W
    rw [Finset.sum_eq_single 14]
    · fin_cases j <;> norm_num [z,seed,a,b,c19Weight,wedge,
        Receiver.axial,Action.lift2,show tip 13 ≠ tip 8 by decide,
        show tip 13 ≠ tip 1 by decide]
    · intro d _ hd
      simp [seed,a d,b d,hd,show tip 13 ≠ tip 8 by decide,show tip 13 ≠ tip 1 by decide]
    · simp
  refine ⟨vacant h u v _ (by decide) (by decide),?_⟩
  rw [second]
  change advance h _ _ (gradP (seed u v) (tip 13)) = _
  rw [gradP,z,z]
  funext j
  fin_cases j <;> simp only [advance,c3Add,c3ScaleReal,adj,force] <;>
    norm_num [seed,Receiver.axial,Action.lift2,Corner.times,wedge,map_ofNat] <;> ring

theorem first_area (u v : UniformCell2) (d : C19Neighbor) (p : atD d ≠ tip 8) (j : Fin 3) :
    areaLap (seed u v) (atD d) j - areaLap (seed u 0) (atD d) j =
    -(routeWeight d : ℂ) * wedge Receiver.axial (Action.lift2 v) j := by
  have q := atD_ne_second d
  unfold areaLap lap scalarC19Laplacian routeWeight
  rw [← Finset.sum_sub_distrib,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  change (c19Weight e : ℂ) * (Count.W (seed u v) (atD d) j -
      Count.W (seed u v) (Count.nb (atD d) e) j) -
    (c19Weight e : ℂ) * (Count.W (seed u 0) (atD d) j -
      Count.W (seed u 0) (Count.nb (atD d) e) j) = _
  by_cases l : Count.nb (atD d) e = tip 1
  · fin_cases j <;> simp [Count.W,seed,p,q,l,show tip 1 ≠ tip 8 by decide,
      wedge,Action.lift2]
    ring
  · simp [Count.W,seed,p,q,l]

theorem relay (h : ℝ) (u v : UniformCell2) (d : C19Neighbor) (j : Fin 3) :
    Count.W (flow h u v 2) (atD d) j - Count.W (flow h u 0 2) (atD d) j =
      2*(h:ℂ)^2 * (routeWeight d : ℂ) * wedge Receiver.axial (Action.lift2 v) j := by
  by_cases p : atD d = tip 8
  · have z : routeWeight d = 0 := by
      have e : ∀ i, Count.nb (tip 8) i ≠ tip 1 := by decide
      simp [routeWeight,p,e]
    have a := occupied h u v
    simp only [cell,Prod.mk.injEq] at a
    simp [Count.W,p,z,a.1,a.2]
  have q := atD_ne_second d
  have z (a b : UniformCell2) : (seed a b).psi (atD d) = 0 := by simp [seed,p,q]
  have r (i : Fin 3) := sub_eq_iff_eq_add.mp (first_area u v d p i)
  simp only [Count.W,vacant h u v _ p q,vacant h u 0 _ p q]
  rw [second,second]
  have ax (a b : UniformCell2) : (seed a b).chi (atD d) = Receiver.axial := rfl
  fin_cases j <;> simp only [wedge,C19Born.next,advance,gradP,
    z,ax,c3Add,
      c3ScaleReal,adj,r] <;>
    norm_num [Receiver.axial,wedge,Action.lift2,map_ofNat] <;> ring

theorem opposite_area (h : ℝ) (u v : UniformCell2) (j : Fin 3) :
    areaLap (flow h u v 2) (tip 13) j - areaLap (flow h u 0 2) (tip 13) j =
      -8*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j := by
  have c : Count.W (flow h u v 2) (tip 13) =
      Count.W (flow h u 0 2) (tip 13) := by
    simp only [Count.W,(early h u v).1,(early h u v).2,
      (early h u 0).1,(early h u 0).2]
  unfold Count.W at c
  have w : ∑ d : C19Neighbor, (c19Weight d : ℂ) * (routeWeight d : ℂ) = 4 := by
    exact_mod_cast weights
  unfold areaLap lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib]
  trans (∑ d : C19Neighbor, (c19Weight d : ℂ) * (routeWeight d : ℂ)) *
    (-2*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j)
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    have r := relay h u v d j
    unfold Count.W at r
    unfold atD Count.nb at r
    dsimp only
    unfold LeanEinstein.Stage1.InfiniteDynamics.W
    rw [c]
    linear_combination -(c19Weight d : ℂ) * r
  · rw [w]
    ring

/-- Difference of the matter fields with the second launch present and absent. -/
def changeP (h : ℝ) (u v : UniformCell2) :=
  (flow h u v 3).psi (tip 13) - (flow h u 0 3).psi (tip 13)

/-- Ordered matter area at the common sampling site. -/
def record (h : ℝ) (u v : UniformCell2) :=
  memory (flow h u v 2) (flow h u v 3) (tip 13)

private theorem splitArea (h : ℝ) (u v : UniformCell2) (j : Fin 3) :
    areaLap (flow h u v 2) (tip 13) j =
      -8*(h:ℂ)^2 * wedge Receiver.axial (Action.lift2 v) j +
      areaLap (flow h u 0 2) (tip 13) j :=
  sub_eq_iff_eq_add.mp (opposite_area h u v j)

private theorem third (h : ℝ) (u v : UniformCell2) :
    flow h u v 3 = C19Born.next h (flow h u v 1) (flow h u v 2) :=
  unique_step (SharedCorner.live h u v 1) (next_step h _ _)

theorem matter (h : ℝ) (u v : UniformCell2) :
    changeP h u v = Corner.times (16*(h:ℂ)^4) (Action.lift2 v) := by
  have z (b : UniformCell2) : (flow h u b 1).psi (tip 13) = 0 := by
    change (seed u b).psi (tip 13) = _
    simp [seed,show tip 13 ≠ tip 8 by decide,show tip 13 ≠ tip 1 by decide]
  unfold changeP
  rw [third h u v,third h u 0]
  funext j
  simp only [Pi.sub_apply,C19Born.next,advance,gradP,z]
  rw [(early h u v).1,(early h u v).2,(early h u 0).1,(early h u 0).2]
  fin_cases j <;> simp only [c3Add,
      c3ScaleReal,adj] <;>
    norm_num [splitArea h u v,Receiver.axial,Action.lift2,wedge,Corner.times,map_ofNat] <;> ring

private theorem same_lap (h : ℝ) (u v : UniformCell2) :
    lap (flow h u v 2).chi (tip 13) = lap (flow h u 0 2).chi (tip 13) := by
  have e (d : C19Neighbor) :
      (flow h u v 2).chi (atD d) = (flow h u 0 2).chi (atD d) := by
    by_cases p : atD d = tip 8
    · rw [p]
      exact (Prod.mk.inj (occupied h u v)).2
    rw [vacant h u v _ p (atD_ne_second d), vacant h u 0 _ p (atD_ne_second d)]
  unfold atD Count.nb at e
  funext j
  simp only [lap,scalarC19Laplacian,e,(early h u v).1,(early h u 0).1]

theorem substrate (h : ℝ) (u v : UniformCell2) :
    (flow h u v 3).chi (tip 13) 2 - (flow h u 0 3).chi (tip 13) 2 = 32/19*(h:ℂ)^6 * overlap u v := by
  rw [third h u v,third h u 0]
  have z (b : UniformCell2) : (flow h u b 1).chi (tip 13) = Receiver.axial := rfl
  simp only [C19Born.next,advance,gradC,same_lap h u v,z]
  rw [(early h u v).1,(early h u v).2,(early h u 0).1,(early h u 0).2]
  simp only [c3Add,
      c3ScaleReal,adj]
  rw [splitArea h u v 1,splitArea h u v 2]
  norm_num [wedge,Receiver.axial,Corner.times,Action.lift2,overlap,map_ofNat]
  ring

theorem recorded (h : ℝ) (u v : UniformCell2) :
    record h u v = 32*(h:ℂ)^6 * Exchange.det u v := by
  have l : Arrival.along u ((flow h u 0 3).psi (tip 13)) := by
    rw [alone]
    exact Arrival.locked h u 0 (by simp [Exchange.det]) 3 (tip 13 - tip 3)
  have m := sub_eq_iff_eq_add.mp (matter h u v)
  unfold record memory
  rw [m,(early h u v).2]
  simp only [wedge,Corner.times,Pi.add_apply,Action.lift2,Exchange.det]
  unfold Arrival.along at l
  linear_combination 2*(h:ℂ)^2 * l

/-- Two simultaneous separated copies of the ordered record, in fixed
component axes. This is an equality of amplitudes, not one-shot outcomes. -/
theorem both (h : ℝ) (u v : UniformCell2) :
    let f := flow h u v
    let D := SharedCorner.record h u v
    4 * memory (f 2) (f 3) (tip 13) = D ∧
    4 * memory (f 2) (f 3) (tip 12) = D := by
  have e : memory (flow h u v 2) (flow h u v 3) (tip 12) = record h u v := by
    rw [← show Opposite.mirror (tip 13) = tip 12 by decide]
    exact Opposite.twin h u v _ 2
  have eq : 4 * record h u v = SharedCorner.record h u v := by
    rw [recorded,SharedCorner.recorded]
    ring
  exact ⟨eq, (congrArg (4 * ·) e).trans eq⟩

end C19Bell.Side
