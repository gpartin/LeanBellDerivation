import LeanBellDerivation.LocalFront

/-! The source is identifiable from each detector plane on its first
arrival layer. No sample from the other plane is used. -/
noncomputable section
namespace C19Bell.Readback
open LeanEinstein.V37Substrate C19Born C19Pauli
open LeanDirac (UniformCell2)
open Outgoing (sheet stamp experiment)
open Front (scene height ray factor)

def sample {D : ℕ} (s t : Bool) (p : Trace (D+3) (sheet (height s D))) :=
  Receiver.transverse (p ⟨ray t s D,by change ray t s D 2 = height s D; rfl⟩
    ⟨D+1,by omega⟩).1

def decode {D : ℕ} (h : ℝ) (s t : Bool) (p : Trace (D+3) (sheet (height s D))) :
    UniformCell2 := fun j => sample s t p j / factor h D

def pair {D : ℕ} (h : ℝ) (s : Bool) (p : Trace (D+3) (sheet (height s D))) :=
  (decode h s true p, decode h s false p)

def localData (D : ℕ) (s : Bool) (f : History) :=
  traceAt (D+3) (sheet (height s D)) f

variable {D : ℕ} {h : ℝ}

theorem exact_spin (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : UniformCell2) (a b s t : Bool) :
    decode h s t (localData D s (scene h D u v l r a b)) = if t then u else v := by
  have nz : factor h D ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')))
  have e := (Prod.mk.inj (Front.lab_leading h u v l r a b far t s)).1
  funext j
  unfold decode sample localData traceAt
  dsimp only [cell]
  rw [e]
  fin_cases j <;> simp [Receiver.transverse,Corner.times,Action.lift2,nz]

theorem received (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : UniformCell2) (a b s : Bool) :
    pair h s (localData D s (scene h D u v l r a b)) = (u,v) := by
  rw [pair,exact_spin hh far,exact_spin hh far]
  rfl

/-- Evaluate exactly the original source observable after local inversion.
The comparison with χ uses its original single-input control. -/
def record {D : ℕ} (h : ℝ) (s : Bool) (p : Trace (D+3) (sheet (height s D))) :=
  let w := pair h s p
  (128*(h:ℂ)^6 * Exchange.det w.1 w.2, 128/19*(h:ℂ)^6 * Optics.overlap w.1 w.2)

theorem recover (hh : 0 < h) (far : 7 ≤ D)
    (u v l r : UniformCell2) (a b s : Bool) :
    let f := scene h D u v l r a b
    let g := scene h D u 0 l r a b
    record h s (localData D s f) =
      (stamp f (Optics.tip 0), (f 3).chi (Optics.tip 0) 2 - (g 3).chi (Optics.tip 0) 2) := by
  intro f g
  have c (w : UniformCell2) :
      (scene h D u w l r a b 3).chi (Optics.tip 0) =
        (SharedCorner.flow h u w 3).chi (Optics.tip 0) :=
    (Prod.mk.inj (Outgoing.central h D u w l r a b (Optics.tip 0) (by decide) (by decide)).2).2
  unfold record f g
  rw [received hh far, (Outgoing.three_records h D u v l r a b).1,c,c]
  exact Prod.ext rfl (SharedCorner.substrate h u v).symm

/-- Before D+1 even the full plane cannot tell any two source pairs apart. -/
theorem earlier {n : ℕ} (early : n < D) (h : ℝ) (u v w z l r : UniformCell2)
    (a b s : Bool) :
    traceAt n (sheet (height s D)) (scene h D u v l r a b) =
    traceAt n (sheet (height s D)) (scene h D w z l r a b) := by
  apply trace_eq ((experiment h D u v l r).free_history h a b)
    ((experiment h D w z l r).free_history h a b)
  intro x hx y path
  have bound := axis_bound path 2
  change x 2 = height s D at hx
  have ny : y 2 ≠ 0 := by cases s <;> simp [height] at hx <;> omega
  have e : y ≠ Optics.tip 8 := fun eq => ny (eq ▸ (by decide : Optics.tip 8 2 = 0))
  have g : y ≠ Optics.tip 1 := fun eq => ny (eq ▸ (by decide : Optics.tip 1 2 = 0))
  simp only [Trial.history, experiment, run, LeanEinstein.Stage1.InfiniteDynamics.evolve, Outgoing.initial, Outgoing.fill, cell]
  split_ifs <;> simp [SharedCorner.flow,run,LeanEinstein.Stage1.InfiniteDynamics.evolve,SharedCorner.seed,e,g]

/-- The earliest observable difference includes the sign under exchange. -/
theorem distinguish (hh : 0 < h) (far : 7 ≤ D) {u : UniformCell2} (hu : u ≠ 0)
    (l r : UniformCell2) (a b s : Bool) :
    let v := SpinTest.partner u
    let x := record h s (localData D s (scene h D u v l r a b))
    let y := record h s (localData D s (scene h D v u l r a b))
    x.1 ≠ 0 ∧ y.1 = -x.1 ∧ y.1 ≠ x.1 := by
  intro v x y
  have id (i j : UniformCell2) :
      (record h s (localData D s (scene h D i j l r a b))).1 =
        SharedCorner.record h i j := by
    rw [record,received hh far,SharedCorner.recorded]
  have p : x.1 ≠ 0 := by
    rw [show x.1 = SharedCorner.record h u v from id u v]
    exact SharedCorner.record_partner_ne_zero hh hu
  have q : y.1 = -x.1 := by
    rw [show y.1 = SharedCorner.record h v u from id v u,
        show x.1 = SharedCorner.record h u v from id u v]
    exact SingletCoefficients.flip h u v
  refine ⟨p,q,?_⟩
  rw [q]
  exact fun eq => p (neg_eq_self.mp eq)

end C19Bell.Readback
