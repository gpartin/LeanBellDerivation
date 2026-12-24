import LeanBellDerivation.StationTurn
import LeanBellDerivation.SingletCoefficients

/-! At the same station that distinguishes the preparations, are
the two components of an opposite-spin arrival mutually exclusive? -/
noncomputable section
namespace C19Bell.Point
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli Repeated
open Stage1Native Stage1Native.SharedAction
open C19Born.Optics (tip quarter)
open SharedCorner (seed flow)
open LeanDirac (UniformCell2)
open SingletCoefficients (up down)
open Front (scene blank)

private def offset : Site := tip 8 - tip 1

private theorem shifted (h : ℝ) (u : UniformCell2) (n : ℕ) :
    flow h u 0 n = Whole.shift offset (flow h 0 u n) := by
  have p (w : UniformCell2) : seed w 0 = Whole.shift offset (seed 0 w) := by
    apply (State.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext x
    have z : Action.lift2 0 = 0 := by funext i; fin_cases i <;> rfl
    have k : x - offset = tip 1 ↔ x = tip 8 := by rw [sub_eq_iff_eq_add]; simp [offset]
    have v : x - offset = tip 8 → x ≠ tip 8 := by
      intro e a
      rw [a] at e
      exact (by decide : tip 8 - offset ≠ tip 8) e
    by_cases b : x - offset = tip 8
    · simp [seed,z,b,v b]
    simp [seed,z,b,k]
  rw [← Whole.translated (SharedCorner.live h 0 u) offset]
  have q : quarter 0 = 0 := by funext j; simp [quarter]
  change run h (seed (quarter u) (quarter 0)) (seed u 0) n =
    run h (Whole.shift offset (seed (quarter 0) (quarter u))) (Whole.shift offset (seed 0 u)) n
  rw [q,p (quarter u),p u]

private theorem shifted_pos (D : ℕ) (far : 1 ≤ D) :
    0 < kernel D (Outgoing.station D - offset) := by
  induction D,far using Nat.le_induction with
  | base =>
    apply via 0 _ 14 (by decide)
    rw [kernel,ite_eq_left (by decide)]
    norm_num
  | succ n _ ih =>
    apply via n _ 5 (by decide)
    have e : nb (Outgoing.station (n+1:ℕ) - offset) 5 = Outgoing.station n - offset := by
      funext j
      change (Outgoing.station (n+1:ℕ) - offset) j + c19Coord j 5 = _
      fin_cases j <;> norm_num [Outgoing.station,Outgoing.dz,c19Coord,tip,offset]
    rwa [e]

private theorem zero_flow (h : ℝ) (n : ℕ) : flow h 0 0 n = blank := by
  have q : quarter 0 = 0 := by funext j; simp [quarter]
  have z0 : seed 0 0 = blank := by
    have f : Action.lift2 0 = 0 := by funext i; fin_cases i <;> rfl
    simp [seed,blank,f]
  rw [flow,q,z0]
  exact congrFun (unique_run (Front.still h)).symm n

variable {h : ℝ} {D : ℕ}

theorem both_off (hh : 0 < h) (far : 7 ≤ D) (s : Bool) (j : Fin 2) :
    atTime h up down D (spot D s) j ≠ 0 := by
  rw [either_side]
  let x := Outgoing.station (D:ℤ)
  have H : x 2 = D := by simp [x,Outgoing.station,Outgoing.dz,tip,c19Coord]
  have K : (x-offset) 2 = D := by simp [H,offset,tip,c19Coord]
  have e := first h up down 0 D x H j
  have k := first h 0 up 0 D (x-offset) K j
  have t : atTime h up 0 D x = atTime h 0 up D (x-offset) := by
    unfold atTime
    rw [shifted]
    rfl
  have z : atTime h 0 0 D (x-offset) j = 0 := by unfold atTime; rw [zero_flow]; rfl
  rw [t] at e
  rw [z,sub_zero] at k
  rw [k] at e
  have f : Front.factor h D ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')))
  change atTime h up down D x j ≠ 0
  rw [sub_eq_iff_eq_add.mp e]
  fin_cases j <;> simp [up,down]
  · exact ⟨f,(shifted_pos D (by omega)).ne'⟩
  · exact ⟨f,(station_pos D (by omega)).ne'⟩

theorem both_live (hh : 0 < h) (far : 7 ≤ D) (l r : UniformCell2) (a b s : Bool) (j : Fin 2) :
    Set.Finite {t : ℝ | incoming h D up down (scale l t) (scale r t) a b s j = 0} := by
  have p : Poly (fun t => incoming h D up down (scale l t) (scale r t) a b s j) :=
    (scene_poly h D (sp_const up) (sp_const down) (scaled l) (scaled r)
      a b (D+1)).1 (spot D s) (Fin.castAdd 1 j)
  have off (v : UniformCell2) : scale v 1 = 0 := by funext i; simp [scale]
  apply p.finite_zeros
  rw [off,off,incoming,reference]
  exact both_off hh far s j

/-- At a common gain the single cube can distinguish three signed
controls while giving two nonzero spin projections on the same arrival.
The reference axis here is the first input. No winner is assigned. -/
theorem simultaneous (hh : 0 < h) (far : 7 ≤ D)
    {l r : UniformCell2} (hl : l ≠ 0) (hr : r ≠ 0) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad,
      scale l t ≠ 0 ∧ scale r t ≠ 0 ∧
      ∀ a b s, let F := test h D up l r t a b s
               F up ≠ F down ∧ F up ≠ F (-down) ∧ F down ≠ F (-down) ∧
               Exchange.det up (F down) ≠ 0 ∧ Optics.overlap up (F down) ≠ 0 := by
  have hu : up ≠ 0 := fun e => by simpa [up] using congrFun e 0
  have rel : SpinTest.partner up = down := by
    funext i
    fin_cases i <;> simp [SpinTest.partner,up,down]
  obtain ⟨bad,f,g⟩ := three_signs hh far hu hl hr
  rw [rel] at g
  let roots := ⋃ a, ⋃ b, ⋃ s, ⋃ j,
    {t : ℝ | incoming h D up down (scale l t) (scale r t) a b s j = 0}
  have small : roots.Finite := Set.finite_iUnion fun a => Set.finite_iUnion fun b =>
    Set.finite_iUnion fun s => Set.finite_iUnion (both_live hh far l r a b s)
  refine ⟨bad ∪ roots,f.union small,?_⟩
  intro t ht
  obtain ⟨x,y,m⟩ := g t (fun e => ht (.inl e))
  refine ⟨x,y,?_⟩
  intro a b s F
  obtain ⟨p,q,z⟩ := m a b s
  have live (j : Fin 2) : F down j ≠ 0 := by
    intro e
    apply ht
    right
    simp only [roots,Set.mem_iUnion]
    exact ⟨a,b,s,j,e⟩
  refine ⟨p,q,z,?_,?_⟩
  · simpa [Exchange.det,up] using live 1
  · simpa [Optics.overlap,up] using live 0

end C19Bell.Point
