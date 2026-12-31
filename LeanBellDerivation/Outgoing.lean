import LeanBellDerivation.Side
import LeanBellDerivation.FullRecord

/-! Opposing local settings are realized in initial field data.
The middle strip contains the original freely colliding input pair.
No switch or message is applied during the update. -/
noncomputable section
namespace C19Bell.Outgoing
open LeanEinstein.Stage1 C19Born
open LeanDirac (UniformCell2)
open InternalChoice (bit view pulse delay delayed signal signal_bit)
open SharedCorner (flow)
open C19Born.Optics (tip)

def dz (z : ℤ) : Site := fun j => if j = 2 then z else 0
def station (z : ℤ) := tip 0 + dz z
def sheet (z : ℤ) : Set Site := {x | x 2 = z}

def localRun (h : ℝ) (w : UniformCell2) (a : Bool) (z : ℤ) : History :=
  fun j => Whole.shift (dz z) (delay h (pulse h w a) j)

theorem local_live (h : ℝ) (w : UniformCell2) (a : Bool) (z : ℤ) :
    FreelyEvolves h (localRun h w a z) := by
  have e : run h (localRun h w a z 0) (localRun h w a z 1) = localRun h w a z :=
    funext (Whole.translated (f := delay h (pulse h w a)) (free _ _ _) (dz z))
  rw [← e]
  exact free _ _ _

theorem dial (h : ℝ) (w : UniformCell2) (a : Bool) (z : ℤ) :
    view (localRun h w a z) (station z) 1 = signal h w a := by
  funext j
  have hp : FreelyEvolves h (pulse h w a) := SharedCorner.live _ _ _
  simp only [view, localRun, delayed hp, cell, Whole.shift, station, add_sub_cancel_right,
    signal, InternalChoice.source, Nat.zero_add]

def fill (p l r : C19Born.Field) : C19Born.Field :=
  let region := fun x : Site => if x 2 < -3 then l else if 3 < x 2 then r else p
  ⟨fun x => (region x).psi x, fun x => (region x).chi x⟩

/-- D is the distance from the source plane to either station.
The meter sees through layer D+4, including layers after the corner's
forward causal cone first reaches that plane. -/
def initial (h : ℝ) (D : ℕ) (u v l r : UniformCell2) (a b : Bool) (j : ℕ) :=
  fill (flow h u v j) (localRun h l a (-(D:ℤ)) j) (localRun h r b D j)

def experiment (h : ℝ) (D : ℕ) (u v l r : UniformCell2) :
    Trial (D+3) (sheet (-(D:ℤ))) (sheet D) where
  first a b := initial h D u v l r a b 0
  second a b := initial h D u v l r a b 1
  left a b x hx y p := by
    change x 2 = -(D:ℤ) at hx
    have e := (axis_bound p 2).2
    have le : y 2 ≤ 3 := by omega
    simp only [initial,cell,fill,ite_eq_right (not_lt.mpr le),and_self]
  right a b x hx y p := by
    change x 2 = (D:ℤ) at hx
    have e := (axis_bound p 2).1
    have le : -3 ≤ y 2 := by omega
    simp only [initial,cell,fill,ite_eq_right (not_lt.mpr le),and_self]

def settings (D : ℕ) (f : History) :=
  (bit (view f (station (-(D:ℤ))) 1), bit (view f (station D) 1))

variable {D : ℕ} {h : ℝ} {l r : UniformCell2}

private theorem view_same {f g : History} (hf : FreelyEvolves h f) (hg : FreelyEvolves h g)
    (x : Site) (hi : Initial 3 x f g) : view f x 1 = view g x 1 := by
  have eq := trace_eq (zone := {x}) hf hg (n := 3) (by
    intro y hy
    have e : y = x := hy
    exact e.symm ▸ hi)
  funext j
  exact congrFun (congrFun eq ⟨x,rfl⟩) ⟨1+j.val,by omega⟩

theorem physical_dials (hh : 0 < h) (far : 7 ≤ D) (hl : l ≠ 0) (hr : r ≠ 0)
    (u v : UniformCell2) (a b : Bool) :
    settings D ((experiment h D u v l r).history h a b) = (a,b) := by
  let t := experiment h D u v l r
  have left : view (t.history h a b) (station (-(D:ℤ))) 1 = signal h l a := by
    rw [← dial h l a (-(D:ℤ))]
    apply view_same (t.free_history h a b) (local_live _ _ _ _)
    intro y path
    have e := (axis_bound path 2).2
    change y 2 ≤ 0 + (-(D:ℤ)) + 3 at e
    have lt : y 2 < -3 := by omega
    simp only [t,Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,ite_eq_left lt,and_self]
  have right : view (t.history h a b) (station D) 1 = signal h r b := by
    rw [← dial h r b D]
    apply view_same (t.free_history h a b) (local_live _ _ _ _)
    intro y path
    have e := (axis_bound path 2).1
    change 0 + (D:ℤ) - 3 ≤ y 2 at e
    have gt : 3 < y 2 := by omega
    have ge : ¬ y 2 < -3 := by omega
    simp only [t,Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,ite_eq_right ge,ite_eq_left gt,and_self]
  change settings D (t.history h a b) = _
  rw [settings,left,right,(signal_bit hh hl a).1,(signal_bit hh hr b).1]

theorem central (h : ℝ) (D : ℕ) (u v l r : UniformCell2) (a b : Bool)
    (x : Site) (lo : -1 ≤ x 2) (hi : x 2 ≤ 1) :
    let f := (experiment h D u v l r).history h a b
    cell (f 2) x = cell (flow h u v 2) x ∧ cell (f 3) x = cell (flow h u v 3) x := by
  intro f
  apply layers ((experiment h D u v l r).free_history h a b) (SharedCorner.live h u v) 2 x
  intro y path
  have e := axis_bound path 2
  have ll : -3 ≤ y 2 := by omega
  have rr : y 2 ≤ 3 := by omega
  simp only [Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,ite_eq_right (not_lt.mpr ll),
    ite_eq_right (not_lt.mpr rr),and_self]

def stamp (f : History) (x : Site) := Arrival.memory (f 2) (f 3) x

theorem three_records (h : ℝ) (D : ℕ) (u v l r : UniformCell2) (a b : Bool) :
    let f := (experiment h D u v l r).history h a b
    stamp f (tip 0) = 128*(h:ℂ)^6 * Exchange.det u v ∧
    4 * stamp f (tip 13) = stamp f (tip 0) ∧
    4 * stamp f (tip 12) = stamp f (tip 0) := by
  intro f
  have eq (x : Site) (lo : -1 ≤ x 2) (hi : x 2 ≤ 1) :
      stamp f x = Arrival.memory (flow h u v 2) (flow h u v 3) x := by
    obtain ⟨p,q⟩ := central h D u v l r a b x lo hi
    unfold stamp Arrival.memory
    rw [(Prod.mk.inj p).1,(Prod.mk.inj q).1]
  rw [eq (tip 0) (by decide) (by decide),eq (tip 13) (by decide) (by decide),
      eq (tip 12) (by decide) (by decide)]
  exact ⟨SharedCorner.recorded h u v, Side.both h u v⟩

end C19Bell.Outgoing
