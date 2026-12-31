import LeanBellDerivation.SingletLaw

/-! The two occupied time layers retain information about the interaction.
Reconstruction is a mathematical inverse, never an extra forward update. -/

noncomputable section
namespace C19Bell.SharedMemory
open LeanEinstein.Stage1 C19Born
open LeanDirac (UniformCell2)
open SharedCorner (flow)
open C19Born.Optics (tip)

abbrev Snapshot := C19Born.Field × C19Born.Field

/-- The acceleration uses the middle layer alone, even in the nonlinear system. -/
theorem reverse_step (h : ℝ) (p q : C19Born.Field) :
    C19Born.next h (C19Born.next h p q) q = p := by
  cases p with
  | mk psi chi =>
    unfold C19Born.next
    congr 1 <;> funext x j <;> simp only [advance] <;> ring

variable {h : ℝ} {f : History}

/-- Restart with exactly the two current states. -/
theorem resume (hf : FreelyEvolves h f) (s : ℕ) :
    run h (f s) (f (s+1)) = fun j => f (s+j) := by
  have ha : FreelyEvolves h (fun j => f (s+j)) := by
    intro j
    simpa only [Nat.add_assoc] using hf (s+j)
  exact (unique_run ha).symm

/-- Use the same update with the two layers in reverse order. -/
theorem reverse_run (hf : FreelyEvolves h f) (s k : ℕ) :
    let r := run h (f (s+k+1)) (f (s+k))
    r k = f (s+1) ∧ r (k+1) = f s := by
  induction k with
  | zero => exact by simp only [Nat.add_zero, run, LeanEinstein.Stage1.InfiniteDynamics.evolve, and_self]
  | succ k ih =>
    let r := run h (f (s+k+2)) (f (s+k+1))
    have back : r 2 = f (s+k) := by
      change C19Born.next h (f (s+k+2)) (f (s+k+1)) = _
      rw [unique_step (hf (s+k)) (next_step h _ _), reverse_step]
    have shift : run h (f (s+k+1)) (f (s+k)) = fun j => r (1+j) := by
      have eq := resume (f := r) (free h _ _) 1
      change run h (f (s+k+1)) (r 2) = _ at eq
      rwa [back] at eq
    dsimp only at ih
    rw [shift] at ih
    dsimp only at ih
    rw [Nat.add_comm 1 k, Nat.add_comm 1 (k+1)] at ih
    exact ih

/-- A later pair determines both the original signed Ψ record and the
original χ at the corner. No equality of χ alone is assumed. -/
def recover (h : ℝ) (k : ℕ) (m : Snapshot) :=
  let r := run h m.2 m.1
  (Arrival.memory (r (k+1)) (r k) (tip 0), (r k).chi (tip 0))

def snapshot (f : History) (k : ℕ) : Snapshot := (f (2+k), f (2+k+1))

theorem recover_corner (h : ℝ) (u v : UniformCell2) (k : ℕ) :
    recover h k (snapshot (flow h u v) k) =
      (128*(h:ℂ)^6 * Exchange.det u v, (flow h u v 3).chi (tip 0)) := by
  obtain ⟨a,b⟩ := reverse_run (SharedCorner.live h u v) 2 k
  unfold recover snapshot
  dsimp only
  rw [b,a]
  exact Prod.ext (SharedCorner.recorded h u v) rfl

/-- Only the later C19 neighborhood of depth k around the corner is
needed. This generally extends well beyond a single detector. -/
theorem recover_local (h : ℝ) (k : ℕ) (m p : Snapshot)
    (eq : ∀ y, Past k (tip 0) y →
      cell m.1 y = cell p.1 y ∧ cell m.2 y = cell p.2 y) :
    recover h k m = recover h k p := by
  have init : Initial k (tip 0) (run h m.2 m.1) (run h p.2 p.1) := by
    intro y hy
    exact ⟨(eq y hy).2, (eq y hy).1⟩
  have e := layers (free h m.2 m.1) (free h p.2 p.1) k (tip 0) init
  simp only [cell, Prod.mk.injEq] at e
  simp only [recover, Arrival.memory, e.1.1, e.2.1, e.1.2]

variable {n : ℕ} {A B : Set Site}

/-- Settings are arguments of the two meters. Nothing is inserted in
the outgoing fields. -/
def onward (f : History) (k : ℕ) : Trial n A B where
  first _ _ := (snapshot f k).1
  second _ _ := (snapshot f k).2
  left _ _ _ _ _ _ := ⟨rfl,rfl⟩
  right _ _ _ _ _ _ := ⟨rfl,rfl⟩

theorem same_history (hf : FreelyEvolves h f) (k : ℕ) (a b : Bool) :
    (onward f k : Trial n A B).history h a b = fun j => f (2+k+j) :=
  resume hf (2+k)

end C19Bell.SharedMemory
