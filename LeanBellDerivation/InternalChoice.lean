import LeanBellDerivation.SharedMemory

/-! The setting labels are read from freely evolving fields. No detector
label is an input to the update. -/
noncomputable section
namespace C19Bell.InternalChoice
open C19Born LeanEinstein.Stage1 LeanEinstein.V37Substrate
open LeanDirac (UniformCell2)
open SharedCorner (flow)
open C19Born.Optics (tip)
open scoped Classical

variable {h : ℝ} {f : History} {u : UniformCell2}

/-- A local detector may implement any deterministic function of its
future trace. The same statement even allows a function of the entire suffix. -/
theorem determined {Y : Type} (pick : History → Y) (s : ℕ) (hf : FreelyEvolves h f) :
    pick (fun j => f (s+j)) = pick (run h (f s) (f (s+1))) :=
  congrArg pick (SharedMemory.resume hf s).symm

abbrev View := Fin 4 → C3 × C3

def view (f : History) (x : Site) (s : ℕ) : View :=
  fun i => cell (f (s+i.val)) x

def source (f : History) := view f (tip 0) 0

/-- The zero/nonzero test of the existing two-layer matter record. -/
def bit (v : View) : Bool := decide (wedge (v 2).1 (v 3).1 0 ≠ 0)

def offset (i : ℤ) : Site := fun j => if j = 0 then i else 0
def atLab (i : ℤ) := tip 0 + offset i

def settings (f : History) :=
  (bit (view f (atLab (-8)) 1), bit (view f (atLab 8) 1))

def angles (f : History) :=
  (inputAxis (settings f).1, analyzerAxis (settings f).2)

def pulse (h : ℝ) (u : UniformCell2) (b : Bool) :=
  flow h u (if b then SpinTest.partner u else u)

def signal (h : ℝ) (u : UniformCell2) (b : Bool) :=
  source (pulse h u b)

/-- For these two specific preparations the same bit is also readable
from χ using the original one-input reference. -/
theorem signal_bit (hh : 0 < h) (hu : u ≠ 0) (b : Bool) :
    bit (signal h u b) = b ∧
    ((signal h u b 3).2 2 = (flow h u 0 3).chi (tip 0) 2 ↔ b = true) := by
  obtain ⟨p,q,_,c,d,_⟩ := SharedCorner.controls hh hu false 0
  cases b
  · change decide (SharedCorner.record h u u ≠ 0) = false ∧
      ((flow h u u 3).chi (tip 0) 2 = _ ↔ false = true)
    simp [p, sub_ne_zero.mp c]
  · change decide (SharedCorner.record h u (SpinTest.partner u) ≠ 0) = true ∧
      ((flow h u (SpinTest.partner u) 3).chi (tip 0) 2 = _ ↔ true = true)
    simp [q, sub_eq_zero.mp d]

/-- Prepend the unique previous state. There is no intervention at the
time of the choice. -/
def delay (h : ℝ) (f : History) :=
  run h (C19Born.next h (f 1) (f 0)) (f 0)

theorem delayed (hf : FreelyEvolves h f) (j : ℕ) : delay h f (1+j) = f j := by
  have e := SharedMemory.resume (f := delay h f) (free _ _ _) 1
  change run h (f 0) (C19Born.next h (C19Born.next h (f 1) (f 0)) (f 0)) = _ at e
  rw [SharedMemory.reverse_step] at e
  change LeanEinstein.Stage1.InfiniteDynamics.evolve h (f 0) (f 1) = _ at e
  rw [← unique_run hf] at e
  exact congrFun e.symm j

def lab (h : ℝ) (u : UniformCell2) (b : Bool) (i : ℤ) : History :=
  fun j => Whole.shift (offset i) (delay h (pulse h u b) j)

theorem lab_free (h : ℝ) (u : UniformCell2) (b : Bool) (i : ℤ) :
    FreelyEvolves h (lab h u b i) := by
  have e : run h (lab h u b i 0) (lab h u b i 1) = lab h u b i :=
    funext (Whole.translated (f := delay h (pulse h u b)) (free _ _ _) (offset i))
  rw [← e]
  exact free _ _ _

theorem lab_view (h : ℝ) (u : UniformCell2) (b : Bool) (i : ℤ) :
    view (lab h u b i) (atLab i) 1 = signal h u b := by
  funext j
  have hp : FreelyEvolves h (pulse h u b) := SharedCorner.live _ _ _
  simp only [view, lab, delayed hp, cell, Whole.shift, atLab, add_sub_cancel_right,
    signal, source, Nat.zero_add]

/-- Three separated regions only on the two initial layers. -/
def fill (p l r : C19Born.Field) : C19Born.Field :=
  let region := fun x : Site =>
    if x 0 < tip 0 0 - 3 then l else if tip 0 0 + 3 < x 0 then r else p
  ⟨fun x => (region x).psi x, fun x => (region x).chi x⟩

def initial (h : ℝ) (u : UniformCell2) (s a b : Bool) (j : ℕ) :=
  fill (pulse h u s j) (lab h u a (-8) j) (lab h u b 8 j)

def world (h : ℝ) (u : UniformCell2) (s a b : Bool) : History :=
  run h (initial h u s a b 0) (initial h u s a b 1)

private theorem view_eq {g : History} (hf : FreelyEvolves h f) (hg : FreelyEvolves h g)
    (x : Site) (s : ℕ) (hs : s ≤ 1) (hi : Initial 3 x f g) :
    view f x s = view g x s := by
  have eq := trace_eq (zone := {x}) hf hg (n := 3) (by
    intro y hy
    have e : y = x := hy
    exact e.symm ▸ hi)
  funext j
  exact congrFun (congrFun eq ⟨x, rfl⟩) ⟨s+j.val, by omega⟩

/-- All three traces occur in a single freely evolved world. -/
theorem three_traces (h : ℝ) (u : UniformCell2) (s a b : Bool) :
    let f := world h u s a b
    FreelyEvolves h f ∧ source f = signal h u s ∧
    view f (atLab (-8)) 1 = signal h u a ∧ view f (atLab 8) 1 = signal h u b := by
  intro f
  have hf : FreelyEvolves h f := free _ _ _
  refine ⟨hf, ?_, ?_, ?_⟩
  · apply view_eq hf (SharedCorner.live _ _ _) _ _ (by decide)
    intro y path
    obtain ⟨lo,hi⟩ := axis_bound path 0
    change tip 0 0 - 3 ≤ y 0 at lo
    change y 0 ≤ tip 0 0 + 3 at hi
    simp only [f, world, run, LeanEinstein.Stage1.InfiniteDynamics.evolve, initial, fill, cell, ite_eq_right (not_lt.mpr lo),
      ite_eq_right (not_lt.mpr hi), pulse, and_self]
  · rw [← lab_view h u a (-8)]
    apply view_eq hf (lab_free _ _ _ _) _ _ (by decide)
    intro y path
    have e := (axis_bound path 0).2
    change y 0 ≤ tip 0 0 + (-8) + 3 at e
    have lt : y 0 < tip 0 0 - 3 := by omega
    simp only [f, world, run, LeanEinstein.Stage1.InfiniteDynamics.evolve, initial, fill, cell, ite_eq_left lt, and_self]
  · rw [← lab_view h u b 8]
    apply view_eq hf (lab_free _ _ _ _) _ _ (by decide)
    intro y path
    have e := (axis_bound path 0).1
    change tip 0 0 + 8 - 3 ≤ y 0 at e
    have gt : tip 0 0 + 3 < y 0 := by omega
    have ge : ¬ y 0 < tip 0 0 - 3 := by omega
    simp only [f, world, run, LeanEinstein.Stage1.InfiniteDynamics.evolve, initial, fill, cell, ite_eq_right ge, ite_eq_left gt, and_self]

theorem four_choices (hh : 0 < h) (hu : u ≠ 0) (s a b : Bool) :
    let f := world h u s a b
    FreelyEvolves h f ∧ source f = signal h u s ∧ bit (source f) = s ∧
      settings f = (a,b) ∧ angles f = (inputAxis a, analyzerAxis b) := by
  obtain ⟨live,src,l,r⟩ := three_traces h u s a b
  intro f
  have t : settings f = (a,b) := by
    unfold settings f
    rw [l,r,(signal_bit hh hu a).1,(signal_bit hh hu b).1]
  exact ⟨live,src,src ▸ (signal_bit hh hu s).1,t,by rw [angles,t]⟩

end C19Bell.InternalChoice
