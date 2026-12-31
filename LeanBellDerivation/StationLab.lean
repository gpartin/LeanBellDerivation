import LeanBellDerivation.Station

/-! Spin sensitivity of the actual station in the presence of both
locally generated settings. Real parameter t scales both lab seeds
by 1-t. The two source inputs are not scaled. -/
noncomputable section
namespace C19Bell.Point
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open LeanDirac (UniformCell2)
open C19Born.Optics (tip quarter)
open Repeated
open SharedCorner (seed flow)
open Outgoing (fill localRun initial experiment)
open Front (blank scene)
open InternalChoice (pulse delay)
open scoped ComplexConjugate

def SP (u : ℝ → UniformCell2) := ∀ j, Poly (fun t => u t j)

theorem sp_const (w : UniformCell2) : SP (fun _ => w) := fun _ => Poly.const _

def scale (l : UniformCell2) (t : ℝ) : UniformCell2 := fun j => (1-(t:ℂ)) * l j

theorem scaled (l : UniformCell2) : SP (scale l) :=
  fun _ => ((Poly.const _).sub Poly.line).mul (Poly.const _)

private theorem turn {l : ℝ → UniformCell2} (hl : SP l) :
    SP (fun t => quarter (l t)) := fun j => (Poly.const _).mul (hl j)

private theorem partner {l : ℝ → UniformCell2} (hl : SP l) :
    SP (fun t => SpinTest.partner (l t)) := by
  intro j
  fin_cases j
  · change Poly (fun t => -conj (l t 1))
    simpa only [zero_sub] using (Poly.const 0).sub (hl 1).star
  · exact (hl 0).star

private theorem seed_poly {u v : ℝ → UniformCell2} (hu : SP u) (hv : SP v) :
    FieldPoly (fun t => seed (u t) (v t)) := by
  have lift {w : ℝ → UniformCell2} (a : SP w) : VectorPoly (fun t => Action.lift2 (w t)) := by
    intro j
    fin_cases j
    · exact a 0
    · exact a 1
    · exact Poly.const _
  constructor
  · intro x
    by_cases p : x = tip 8
    · simpa only [seed,ite_eq_left p] using lift hu
    by_cases q : x = tip 1
    · simpa only [seed,ite_eq_right p,ite_eq_left q] using lift hv
    simp only [seed,ite_eq_right p,ite_eq_right q]
    exact fun _ => Poly.const _
  · exact fun _ _ => Poly.const _

private theorem lab_poly (h : ℝ) {l : ℝ → UniformCell2} (hl : SP l)
    (a : Bool) (z : ℤ) (j : ℕ) (hj : j ≤ 1) :
    FieldPoly (fun t => localRun h (l t) a z j) := by
  let w := fun t => if a then SpinTest.partner (l t) else l t
  have hw : SP w := by cases a; exact hl; exact partner hl
  have p := seed_poly hl hw
  have q := seed_poly (turn hl) (turn hw)
  have f : FieldPoly (fun t => delay h (pulse h (l t) a) j) := by
    interval_cases j
    · exact run_poly h p q 2
    · exact q
  exact ⟨fun x => f.1 (x - Outgoing.dz z),fun x => f.2 (x - Outgoing.dz z)⟩

private theorem initial_poly (h : ℝ) (D : ℕ) {u v l r : ℝ → UniformCell2}
    (hu : SP u) (hv : SP v) (hl : SP l) (hr : SP r) (a b : Bool)
    (j : ℕ) (hj : j ≤ 1) :
    FieldPoly (fun t => initial h D (u t) (v t) (l t) (r t) a b j) := by
  have src := run_poly h (seed_poly (turn hu) (turn hv)) (seed_poly hu hv) j
  have L := lab_poly h hl a (-(D:ℤ)) j hj
  have R := lab_poly h hr b D j hj
  have parts (x : Site) :
      ∃ p : ℝ → C19Born.Field, FieldPoly p ∧ ∀ t,
        cell (initial h D (u t) (v t) (l t) (r t) a b j) x = cell (p t) x := by
    by_cases lo : x 2 < -3
    · exact ⟨_,L,fun _ => by simp only [cell,initial,fill,ite_eq_left lo]⟩
    by_cases hi : 3 < x 2
    · exact ⟨_,R,fun _ => by simp only [cell,initial,fill,ite_eq_right lo,ite_eq_left hi]⟩
    exact ⟨_,src,fun _ => by simp only [cell,initial,flow,fill,ite_eq_right lo,ite_eq_right hi]⟩
  constructor <;> intro x <;> obtain ⟨p,hp,e⟩ := parts x
  · simp only [fun t => (Prod.mk.inj (e t)).1]
    exact hp.1 x
  · simp only [fun t => (Prod.mk.inj (e t)).2]
    exact hp.2 x

theorem scene_poly (h : ℝ) (D : ℕ) {u v l r : ℝ → UniformCell2}
    (hu : SP u) (hv : SP v) (hl : SP l) (hr : SP r) (a b : Bool) (n : ℕ) :
    FieldPoly (fun t => scene h D (u t) (v t) (l t) (r t) a b n) :=
  run_poly h (initial_poly h D hu hv hl hr a b 0 (by decide))
    (initial_poly h D hu hv hl hr a b 1 le_rfl) n

private theorem empty (h : ℝ) (a : Bool) (z : ℤ) (j : ℕ) (hj : j ≤ 1) :
    localRun h 0 a z j = blank := by
  have z0 : seed 0 0 = blank := by
    have f : Action.lift2 0 = 0 := by funext i; fin_cases i <;> rfl
    simp [seed,blank,f]
  have t : quarter 0 = 0 := by funext i; simp [quarter]
  have s : SpinTest.partner 0 = 0 := by funext i; fin_cases i <;> simp [SpinTest.partner]
  have e : delay h (pulse h 0 a) j = blank := by
    interval_cases j <;> simp [delay,pulse,flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,s,t,z0,Front.rest]
  rw [localRun,e]
  rfl

theorem reference (h : ℝ) (D : ℕ) (u v : UniformCell2) (a b : Bool) :
    scene h D u v 0 0 a b = flow h u v := by
  have same (x : Site) (nz : x 2 ≠ 0) (p q : UniformCell2) :
      cell (seed p q) x = cell blank x := by
    have L : x ≠ tip 8 := fun e => nz (e ▸ (by decide : tip 8 2 = 0))
    have R : x ≠ tip 1 := fun e => nz (e ▸ (by decide : tip 1 2 = 0))
    simp [cell,seed,L,R,blank]
  have init (j : ℕ) (hj : j ≤ 1) : initial h D u v 0 0 a b j = flow h u v j := by
    have e (x : Site) : cell (initial h D u v 0 0 a b j) x = cell (flow h u v j) x := by
      rw [initial,empty h a _ j hj,empty h b _ j hj]
      have off (nz : x 2 ≠ 0) : cell (flow h u v j) x = cell blank x := by
        interval_cases j
        · exact same x nz _ _
        · exact same x nz _ _
      simp only [cell,fill]
      split_ifs
      · exact (off (by omega)).symm
      · exact (off (by omega)).symm
      · rfl
    apply (State.mk.injEq ..).mpr
    exact ⟨funext fun x => (Prod.mk.inj (e x)).1,funext fun x => (Prod.mk.inj (e x)).2⟩
  change run h (initial h D u v 0 0 a b 0) (initial h D u v 0 0 a b 1) = _
  rw [init 0 (by decide),init 1 le_rfl]
  rfl

def incoming (h : ℝ) (D : ℕ) (u v l r : UniformCell2) (a b s : Bool) :=
  Receiver.transverse ((scene h D u v l r a b (D+1)).psi (spot D s))

/-- At most finitely many common laboratory gains can hide a given
change of second input at this one site, for fixed positive h and D. -/
theorem collisions {h : ℝ} (hh : 0 < h) {D : ℕ} (far : 7 ≤ D)
    (u : UniformCell2) {v w : UniformCell2} (ne : v ≠ w)
    (l r : UniformCell2) (a b s : Bool) :
    Set.Finite {t : ℝ | incoming h D u v (scale l t) (scale r t) a b s =
                        incoming h D u w (scale l t) (scale r t) a b s} := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (separate hh (D := D) (by omega) u ne s)
  have poly (i : UniformCell2) : Poly (fun t =>
      incoming h D u i (scale l t) (scale r t) a b s j) :=
    (scene_poly h D (sp_const u) (sp_const i) (scaled l) (scaled r)
      a b (D+1)).1 (spot D s) (Fin.castAdd 1 j)
  have d := (poly v).sub (poly w)
  have off (p : UniformCell2) : scale p 1 = 0 := by funext i; simp [scale]
  have F := d.finite_zeros (by
    rw [off,off,incoming,incoming,reference,reference]
    exact sub_ne_zero.mpr hj)
  exact F.subset fun t e => sub_eq_zero.mpr (congrFun e j)

end C19Bell.Point
