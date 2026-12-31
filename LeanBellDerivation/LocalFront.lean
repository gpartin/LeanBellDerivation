import LeanBellDerivation.Front

/-! In the existing two-lab preparation the first two *post-start*
layers agree with the source alone outside the central x strip. This
uses the exact freely delayed laboratory pulses at both settings. -/
noncomputable section
namespace C19Bell.Front
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open LeanDirac (UniformCell2)
open C19Born.Optics (tip)
open SharedCorner (flow seed)
open Outgoing (experiment localRun local_live dz fill initial)
open InternalChoice (pulse delay delayed)

def outer (x : Site) := x 0 < -1 ∨ 1 < x 0

private theorem empty_seed (u v : UniformCell2) (x : Site) (e : x 2 ≠ 0 ∨ outer x) :
    cell (seed u v) x = cell blank x := by
  have p : x ≠ tip 8 := by
    intro eq
    rw [eq] at e
    exact (by decide : ¬ ((tip 8) 2 ≠ 0 ∨ ((tip 8) 0 < -1 ∨ 1 < (tip 8) 0)) ) e
  have q : x ≠ tip 1 := by
    intro eq
    rw [eq] at e
    exact (by decide : ¬ ((tip 1) 2 ≠ 0 ∨ ((tip 1) 0 < -1 ∨ 1 < (tip 1) 0)) ) e
  simp [cell,seed,blank,p,q]

private theorem lab_first (h : ℝ) (w : UniformCell2) (a : Bool) (z : ℤ)
    (x : Site) (e : x 2 ≠ z ∨ outer x) :
    cell (localRun h w a z 1) x = cell blank x := by
  have p : (x - dz z) 2 ≠ 0 ∨ outer (x - dz z) := by
    simp [outer,dz] at e ⊢
    omega
  change cell (seed (Optics.quarter w)
    (Optics.quarter (if a then SpinTest.partner w else w))) (x - dz z) = _
  exact empty_seed _ _ _ p

private theorem lab_second (h : ℝ) (w : UniformCell2) (a : Bool) (z : ℤ)
    (x : Site) (e : outer x) :
    cell (localRun h w a z 2) x = cell blank x := by
  have hp : FreelyEvolves h (pulse h w a) := SharedCorner.live _ _ _
  have eq : delay h (pulse h w a) 2 = pulse h w a 1 := delayed hp 1
  rw [localRun,eq]
  change cell (seed w (if a then SpinTest.partner w else w)) (x - dz z) = _
  exact empty_seed _ _ _ (.inr (by simpa [outer,dz] using e))

variable {D : ℕ} (h : ℝ) (u v l r : UniformCell2) (a b : Bool)

abbrev scene (h : ℝ) (D : ℕ) (u v l r : UniformCell2) (a b : Bool) :=
  (experiment h D u v l r).history h a b

private theorem across (far : 7 ≤ D) (x : Site) (e : outer x) :
    cell (scene h D u v l r a b 1) x = cell (flow h u v 1) x ∧
    cell (scene h D u v l r a b 2) x = cell (flow h u v 2) x := by
  let f := scene h D u v l r a b
  let g := flow h u v
  let L := localRun h l a (-(D:ℤ))
  let R := localRun h r b D
  have left (y : Site) (j : ℕ) (s : j ≤ 1) (lt : y 2 < -3) :
      cell (f j) y = cell (L j) y := by
    interval_cases j <;> simp only [f,Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,ite_eq_left lt,L]
  have right (y : Site) (j : ℕ) (s : j ≤ 1) (gt : 3 < y 2) :
      cell (f j) y = cell (R j) y := by
    have ge : ¬ y 2 < -3 := by omega
    interval_cases j <;> simp only [f,Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,
      ite_eq_right ge,ite_eq_left gt,R]
  have center (y : Site) (j : ℕ) (s : j ≤ 1) (lo : -3 ≤ y 2) (hi : y 2 ≤ 3) :
      cell (f j) y = cell (g j) y := by
    interval_cases j <;> simp only [f,Trial.history,experiment,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,initial,fill,cell,
      ite_eq_right (not_lt.mpr lo),ite_eq_right (not_lt.mpr hi),g]
  have middle (y : Site) (lo : -4 ≤ y 2) (hi : y 2 ≤ 4) :
      cell (f 1) y = cell (g 1) y := by
    by_cases lt : y 2 < -3
    · rw [left y 1 le_rfl lt,lab_first _ _ _ _ _ (.inl (by omega))]
      exact (empty_seed u v y (.inl (by omega))).symm
    by_cases gt : 3 < y 2
    · rw [right y 1 le_rfl gt,lab_first _ _ _ _ _ (.inl (by omega))]
      exact (empty_seed u v y (.inl (by omega))).symm
    exact center _ _ le_rfl (by omega) (by omega)
  have two (p : History) (hp : FreelyEvolves h p) : p 2 = C19Born.next h (p 0) (p 1) :=
    unique_step (hp 0) (next_step h _ _)
  have hf : FreelyEvolves h f := (experiment h D u v l r).free_history h a b
  have bound (y : Site) (p : Past 1 x y) := axis_bound p 2
  have quiet (k : ℤ) (w : UniformCell2) (c : Bool) (out : beyond 1 x) :
      cell (localRun h w c k 1) x = cell (g 1) x ∧
      cell (localRun h w c k 2) x = cell (g 2) x := by
    obtain ⟨p,q⟩ := untouched h u v 1 x out
    exact ⟨(lab_first h w c k x (.inr e)).trans p.symm,(lab_second h w c k x e).trans q.symm⟩
  have useLab (k : ℤ) (w : UniformCell2) (c : Bool) (out : beyond 1 x)
      (base : cell (f 0) x = cell (localRun h w c k 0) x)
      (same : ∀ y, Past 1 x y → cell (f 1) y = cell (localRun h w c k 1) y) :
      cell (f 1) x = cell (g 1) x ∧ cell (f 2) x = cell (g 2) x := by
    have q := same x (.stay (.here x))
    have match2 : cell (f 2) x = cell (localRun h w c k 2) x := by
      rw [two f hf,two _ (local_live h w c k)]
      exact step_local _ base q fun d => same _ (.step d (.here _))
    have P := quiet k w c out
    exact ⟨q.trans P.1,match2.trans P.2⟩
  by_cases lt : x 2 < -3
  · apply useLab (-(D:ℤ)) l a (by unfold beyond; omega) (left x 0 (by decide) lt)
    intro y p
    have hb := bound y p
    by_cases low : y 2 < -3
    · exact left y 1 le_rfl low
    rw [middle y (by omega) (by omega),lab_first _ _ _ _ _ (.inl (by omega))]
    exact empty_seed u v y (.inl (by omega))
  by_cases gt : 3 < x 2
  · apply useLab D r b (by unfold beyond; omega) (right x 0 (by decide) gt)
    intro y p
    have hb := bound y p
    by_cases high : 3 < y 2
    · exact right y 1 le_rfl high
    rw [middle y (by omega) (by omega),lab_first _ _ _ _ _ (.inl (by omega))]
    exact empty_seed u v y (.inl (by omega))
  have p := center x 0 (by decide) (by omega) (by omega)
  have q := center x 1 le_rfl (by omega) (by omega)
  refine ⟨q,?_⟩
  change cell (f 2) x = cell (g 2) x
  rw [two f hf,two g (SharedCorner.live h u v)]
  apply step_local h p q
  intro d
  have hb := bound _ (.step d (.here _))
  exact middle _ (by omega) (by omega)

theorem lab_leading (far : 7 ≤ D) (t s : Bool) :
    cell (scene h D u v l r a b (D+1)) (ray t s D) =
      (Corner.times (factor h D) (Action.lift2 (if t then u else v)),Receiver.axial) := by
  refine Eq.trans ?_ (leading h u v t s D)
  cases D with
  | zero => omega
  | succ n =>
    let f := scene h (n+1) u v l r a b
    let g := flow h u v
    have shift (p : History) (hp : FreelyEvolves h p) :
        FreelyEvolves h (fun j => p (j+1)) := by
      intro j
      exact hp (j+1)
    have hf := shift f ((experiment h (n+1) u v l r).free_history h a b)
    have hg := shift g (SharedCorner.live h u v)
    refine (layers hf hg n (ray t s (n+1)) ?_).2
    intro y path
    have e := axis_bound path 0
    apply across h u v l r a b far
    cases t <;> simp [ray,height] at e <;> unfold outer <;> omega

end C19Bell.Front
