import LeanBellDerivation.Ensembles

/-! Leading-edge data on the two detector planes. All evaluations
are in the native recurrence, including the χ update. -/
noncomputable section
namespace C19Bell.Front
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open LeanDirac (UniformCell2)
open C19Born.Optics (tip)
open SharedCorner (flow seed)

def blank : C19Born.Field := ⟨fun _ => 0, fun _ => Receiver.axial⟩

theorem rest (h : ℝ) : C19Born.next h blank blank = blank := by
  apply (State.mk.injEq ..).mpr
  constructor
  · funext x j
    have z : areaLap blank x = 0 := by
      funext i
      simp [areaLap,lap,scalarC19Laplacian,blank]
    simp only [advance,gradP,z]
    fin_cases j <;> simp [blank,adj,c3Add,c3ScaleReal]
  · funext x
    exact vacant_axial h (p := blank) (q := blank) rfl rfl rfl

theorem still (h : ℝ) : FreelyEvolves h (fun _ => blank) := by
  intro n
  have e := next_step h blank blank
  rw [rest] at e
  exact e

def beyond (n : ℕ) (x : Site) :=
  x 0 > (n:ℤ) + 1 ∨ x 0 < -((n:ℤ)+1) ∨ x 2 > (n:ℤ) ∨ x 2 < -(n:ℤ)

theorem untouched (h : ℝ) (u v : UniformCell2) (n : ℕ) (x : Site) (out : beyond n x) :
    cell (flow h u v n) x = cell blank x ∧ cell (flow h u v (n+1)) x = cell blank x := by
  apply layers (SharedCorner.live h u v) (still h) n x
  intro y path
  have a := axis_bound path 0
  have b := axis_bound path 2
  unfold beyond at out
  have skip (j : C19Neighbor)
      (lo : -1 ≤ tip j 0) (hi : tip j 0 ≤ 1) (z : tip j 2 = 0) : y ≠ tip j := by
    intro e
    rw [e] at a b
    omega
  have p := skip 8 (by decide) (by decide) (by decide)
  have q := skip 1 (by decide) (by decide) (by decide)
  simp [cell,flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,seed,blank,p,q]

def height (s : Bool) (n : ℕ) : ℤ := if s then n else -(n:ℤ)

def ray (t s : Bool) (n : ℕ) : Site := fun j =>
  if j = 0 then height t (n+1) else if j = 1 then (if t then -1 else 0)
  else height s n

def back (t s : Bool) : C19Neighbor :=
  if t then (if s then 10 else 11) else (if s then 12 else 13)

theorem outside (t s : Bool) (n : ℕ) : beyond n (ray t s (n+1)) := by
  cases t <;> simp [beyond,ray,height]
  omega

theorem prior (t s : Bool) (n : ℕ) :
    infiniteGeometry.neighbor (ray t s (n+1)) (back t s) = ray t s n := by
  funext j
  change ray t s (n+1) j + c19Coord j (back t s) = _
  cases t <;> cases s <;> fin_cases j <;>
    norm_num [ray,height,back,c19Coord]

private theorem inward (t s : Bool) (d : C19Neighbor) (hd : d ≠ back t s) :
    (if t then 0 ≤ c19Coord 0 d else c19Coord 0 d ≤ 0) ∨
    (if s then 0 ≤ c19Coord 2 d else c19Coord 2 d ≤ 0) := by
  revert t s d
  decide

theorem off_ray (t s : Bool) (n : ℕ) (d : C19Neighbor) (hd : d ≠ back t s) :
    beyond n (infiniteGeometry.neighbor (ray t s (n+1)) d) := by
  have e := inward t s d hd
  let x := ray t s (n+1)
  change x 0 + c19Coord 0 d > (n:ℤ)+1 ∨ x 0 + c19Coord 0 d < -((n:ℤ)+1) ∨
    x 2 + c19Coord 2 d > (n:ℤ) ∨ x 2 + c19Coord 2 d < -(n:ℤ)
  cases t <;> cases s <;> simp [x,ray,height] at e ⊢ <;> omega

/-- A fresh site with a single active edge predecessor. -/
theorem advance_edge (h : ℝ) {p q : C19Born.Field} (x : Site) (d : C19Neighbor)
    (unit : c19Weight d = 1) (P : cell p x = cell blank x) (Q : cell q x = cell blank x)
    (empty : ∀ e, e ≠ d → cell q (infiniteGeometry.neighbor x e) = cell blank (infiniteGeometry.neighbor x e))
    (w : UniformCell2) (a : ℂ)
    (src : cell q (infiniteGeometry.neighbor x d) =
      (Corner.times a (Action.lift2 w),Receiver.axial)) :
    cell (C19Born.next h p q) x =
      (Corner.times (2*(h:ℂ)^2*a) (Action.lift2 w),Receiver.axial) := by
  simp only [cell,blank,Prod.mk.injEq] at P Q empty src
  have chi (e) : q.chi (infiniteGeometry.neighbor x e) = Receiver.axial := by
    by_cases eq : e = d
    · exact eq.symm ▸ src.2
    exact (empty e eq).2
  have lap0 : lap q.chi x = 0 := by
    funext j
    simp [lap,scalarC19Laplacian,chi,Q.2]
  have force (j : Fin 3) : areaLap q x j =
      -wedge Receiver.axial (Corner.times a (Action.lift2 w)) j := by
    unfold areaLap lap scalarC19Laplacian
    unfold LeanEinstein.Stage1.InfiniteDynamics.W
    rw [Finset.sum_eq_single d]
    · have z : wedge Receiver.axial 0 = 0 := by funext k; fin_cases k <;> simp [wedge]
      simp [unit,Q.1,Q.2,src.1,src.2,z]
    · intro e _ he
      simp [Q.1,Q.2,(empty e he).1,(empty e he).2]
    · simp
  apply Prod.ext
  · change advance h (p.psi x) (q.psi x) (gradP q x) = _
    funext j
    fin_cases j <;> simp only [advance,gradP,P.1,Q.1,Q.2,c3Add,c3ScaleReal,adj,force] <;>
      norm_num [Receiver.axial,wedge,Action.lift2,Corner.times,map_ofNat] <;> ring
  · change advance h (p.chi x) (q.chi x) (gradC q x) = _
    rw [gradC,lap0,P.2,Q.2,Q.1]
    funext j
    fin_cases j <;> norm_num [advance,c3Add,c3ScaleReal,Receiver.axial,adj,density,
      Fin.sum_univ_succ,Complex.normSq_apply]

def factor (h : ℝ) (n : ℕ) := (2*(h:ℂ)^2)^n

theorem leading (h : ℝ) (u v : UniformCell2) (t s : Bool) (n : ℕ) :
    cell (flow h u v (n+1)) (ray t s n) =
      (Corner.times (factor h n) (Action.lift2 (if t then u else v)),Receiver.axial) := by
  induction n with
  | zero =>
    have site : ray t s 0 = if t then tip 8 else tip 1 := by cases t <;> cases s <;> decide
    have unit (w : C3) : Corner.times 1 w = w := by funext j; simp [Corner.times]
    cases t <;> simp [site,cell,flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,seed,factor,unit,show tip 1 ≠ tip 8 by decide]
  | succ n ih =>
    have p := untouched h u v n _ (outside t s n)
    have wt : c19Weight (back t s) = 1 := by cases t <;> cases s <;> norm_num [c19Weight,back]
    rw [unique_step (SharedCorner.live h u v n) (next_step h _ _)]
    rw [show factor h (n+1) = 2*(h:ℂ)^2 * factor h n by unfold factor; rw [pow_succ']]
    apply advance_edge h _ (back t s) wt p.1 p.2
    · exact fun d ne => (untouched h u v n _ (off_ray t s n d ne)).2
    · rw [prior]
      exact ih

end C19Bell.Front
