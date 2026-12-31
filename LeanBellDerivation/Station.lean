import LeanBellDerivation.Readback

/-! Leading response of the central station. The axial no-apparatus
calculation will be used only as a polynomial witness. -/
noncomputable section
namespace C19Bell.Point
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open Stage1Native Stage1Native.SharedAction
open LeanDirac (UniformCell2)
open C19Born.Optics (tip)
open SharedCorner (seed flow)
open Front (blank)

abbrev nb := infiniteGeometry.neighbor

/-- Count every shortest descending path ending at the second launch. -/
def kernel : ℕ → Site → ℝ
  | 0, x => if x = tip 1 then 1 else 0
  | n+1, x => ∑ d : C19Neighbor, c19Weight d *
      (if c19Coord 2 d = -1 then kernel n (nb x d) else 0)

private theorem wpos (d : C19Neighbor) : 0 < c19Weight d := by
  unfold c19Weight
  split <;> norm_num

theorem nonneg (n : ℕ) (x : Site) : 0 ≤ kernel n x := by
  induction n generalizing x with
  | zero => rw [kernel]; split <;> norm_num
  | succ n ih =>
    rw [kernel]
    exact Finset.sum_nonneg fun d _ =>
      mul_nonneg (wpos d).le (by split; exact ih _; exact le_rfl)

theorem via (n : ℕ) (x : Site) (d : C19Neighbor) (z : c19Coord 2 d = -1)
    (p : 0 < kernel n (nb x d)) : 0 < kernel (n+1) x := by
  rw [kernel]
  apply Finset.sum_pos'
  · intro e _
    apply mul_nonneg (wpos e).le
    split
    · exact nonneg _ _
    · exact le_rfl
  exact ⟨d,Finset.mem_univ _,mul_pos (wpos d) (by rw [ite_eq_left z]; exact p)⟩

theorem station_pos (D : ℕ) (far : 2 ≤ D) :
    0 < kernel D (Outgoing.station D) := by
  induction D, far using Nat.le_induction with
  | base =>
    apply via 1 _ 10 (by decide)
    apply via 0 _ 10 (by decide)
    rw [kernel,ite_eq_left (by decide)]
    norm_num
  | succ n _ ih =>
    apply via n _ 5 (by decide)
    have e : nb (Outgoing.station (n+1:ℕ)) 5 = Outgoing.station n := by
      funext j
      change Outgoing.station (n+1:ℕ) j + c19Coord j 5 = _
      fin_cases j <;> norm_num [Outgoing.station,Outgoing.dz,c19Coord,tip]
    rwa [e]

private theorem height (n : ℕ) (x : Site) (hx : x 2 = (n:ℤ)+1) (d : C19Neighbor) :
    (c19Coord 2 d = -1 ∧ nb x d 2 = n) ∨ (c19Coord 2 d ≠ -1 ∧ (n:ℤ) < nb x d 2) := by
  have low : ∀ i, -1 ≤ c19Coord 2 i := by decide
  have e : nb x d 2 = x 2 + c19Coord 2 d := rfl
  have := low d
  omega

theorem fresh (h : ℝ) (u v : UniformCell2) (n : ℕ) (x : Site) (hx : x 2 = n) :
    (flow h u v (n+1)).chi x = Receiver.axial := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    push_cast at hx
    obtain ⟨p,q⟩ := Front.untouched h u v n x (by unfold Front.beyond; omega)
    simp only [cell,Prod.mk.injEq,blank] at p q
    have hood (d : C19Neighbor) :
        (flow h u v (n+1)).chi (nb x d) = Receiver.axial := by
      rcases height n x hx d with e|e
      · exact ih _ e.2
      exact (Prod.mk.inj (Front.untouched h u v n (nb x d)
        (.inr (.inr (.inl e.2)))).2).2
    have z : lap (flow h u v (n+1)).chi x = 0 := by
      unfold nb at hood
      funext j
      simp [lap,scalarC19Laplacian,hood,q.2]
    rw [unique_step (SharedCorner.live h u v n) (next_step h _ _)]
    change advance h _ _ (gradC _ x) = _
    rw [gradC,z,p.2,q.2,q.1]
    funext j
    fin_cases j <;> norm_num [advance,c3Add,c3ScaleReal,Receiver.axial,adj,density,
      Fin.sum_univ_succ,Complex.normSq_apply]

/-- The incoming neighbor sum controls both transverse components. -/
private theorem step (h : ℝ) (p q : C19Born.Field) (x : Site)
    (e : p.psi x = 0) (z : q.psi x = 0) (a : q.chi x = Receiver.axial)
    (b : ∀ d, q.chi (nb x d) = Receiver.axial) (i : Fin 2) :
    Receiver.transverse ((C19Born.next h p q).psi x) i =
      2*(h:ℂ)^2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        Receiver.transverse (q.psi (nb x d)) i := by
  have w (j : Fin 2) : areaLap q x j.succ =
      19 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        Receiver.transverse (q.psi (nb x d)) j := by
    unfold areaLap lap scalarC19Laplacian
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold nb at *
    unfold LeanEinstein.Stage1.InfiniteDynamics.W
    simp only [z,a,b d]
    fin_cases j <;> norm_num [wedge,Receiver.axial,Receiver.transverse] <;> ring
  have p1 := w 0
  have p2 := w 1
  change areaLap q x 1 = _ at p1
  change areaLap q x 2 = _ at p2
  fin_cases i <;> simp only [Receiver.transverse,C19Born.next,advance,gradP,e,z,a] <;>
    norm_num [adj,c3Add,c3ScaleReal,Receiver.axial,p1,p2,Receiver.transverse,map_ofNat] <;> ring

def atTime (h : ℝ) (u v : UniformCell2) (n : ℕ) (x : Site) :=
  Receiver.transverse ((flow h u v (n+1)).psi x)

theorem first (h : ℝ) (u v w : UniformCell2) (n : ℕ) (x : Site) (hx : x 2 = n)
    (j : Fin 2) :
    atTime h u v n x j - atTime h u w n x j =
      Front.factor h n * (kernel n x : ℂ) * (v j - w j) := by
  induction n generalizing x with
  | zero =>
    by_cases a : x = tip 1
    · subst x
      fin_cases j <;> simp [atTime,flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,seed,kernel,Front.factor,
        show tip 1 ≠ tip 8 by decide,Receiver.transverse,Action.lift2]
    · simp [atTime,flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,seed,kernel,a]
  | succ n ih =>
    push_cast at hx
    have step' (t : UniformCell2) :
        atTime h u t (n+1) x j =
          2*(h:ℂ)^2 * ∑ d : C19Neighbor, (c19Weight d:ℂ) * atTime h u t n (nb x d) j := by
      obtain ⟨p,q⟩ := Front.untouched h u t n x (by unfold Front.beyond; omega)
      unfold atTime
      rw [unique_step (SharedCorner.live h u t n) (next_step h _ _)]
      apply step _ _ _ _ (Prod.mk.inj p).1 (Prod.mk.inj q).1 (Prod.mk.inj q).2
      intro d
      rcases height n x hx d with l|l
      · exact fresh h u t n _ l.2
      exact (Prod.mk.inj (Front.untouched h u t n (nb x d) (.inr (.inr (.inl l.2)))).2).2
    rw [step',step',← mul_sub,← Finset.sum_sub_distrib,kernel,Complex.ofReal_sum,
      Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_sub]
    rcases height n x hx d with l|l
    · rw [ite_eq_left l.1,ih _ l.2,Complex.ofReal_mul]
      unfold Front.factor
      rw [pow_succ]
      ring
    · have q (t) : atTime h u t n (nb x d) j = 0 := by
        unfold atTime
        rw [(Prod.mk.inj (Front.untouched h u t n (nb x d) (.inr (.inr (.inl l.2)))).2).1]
        rfl
      rw [ite_eq_right l.1,q,q]
      simp

def spot (D : ℕ) (s : Bool) := Outgoing.station (Front.height s D)

theorem either_side (h : ℝ) (u v : UniformCell2) (D : ℕ) (s : Bool) :
    atTime h u v D (spot D s) = atTime h u v D (Outgoing.station D) := by
  cases s
  · have eq : spot D false = Opposite.mirror (Outgoing.station D) := by
      funext i
      fin_cases i <;> simp [spot,Front.height,Opposite.mirror,Outgoing.station,
        Outgoing.dz,tip,c19Coord]
    unfold atTime
    rw [eq,(Prod.mk.inj (Opposite.reflected h u v (D+1) (Outgoing.station D))).1]
  · rfl

theorem separate {h : ℝ} (hh : 0 < h) {D : ℕ} (far : 2 ≤ D) (u : UniformCell2)
    {v w : UniformCell2} (ne : v ≠ w) (s : Bool) :
    atTime h u v D (spot D s) ≠ atTime h u w D (spot D s) := by
  rw [either_side,either_side]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have f : Front.factor h D ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')))
  have k := Complex.ofReal_ne_zero.mpr (station_pos D far).ne'
  intro eq
  apply mul_ne_zero (mul_ne_zero f k) (sub_ne_zero.mpr hj)
  have z : Outgoing.station (D:ℤ) 2 = (D:ℤ) := by
    simp [Outgoing.station,Outgoing.dz,tip,c19Coord]
  rw [← first h u v w D _ z j,eq,sub_self]

end C19Bell.Point
