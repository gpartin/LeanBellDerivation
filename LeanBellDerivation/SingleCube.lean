import LeanBellDerivation.StationLab

/-! A single station's ability to distinguish a known preparation
family. No decoder is added to the evolution. -/
noncomputable section
namespace C19Bell.Point
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born C19Pauli
open LeanDirac (UniformCell2)
open SharedCorner (flow)
open Outgoing (experiment)
open Front (scene)
open SpinTest (partner)

abbrev Log := ℕ → C3 × C3
def logAt (D : ℕ) (s : Bool) (f : History) : Log := fun j => cell (f j) (spot D s)
def atFirst (D : ℕ) (H : Log) := Receiver.transverse (H (D+1)).1

variable {D : ℕ} {h : ℝ}

theorem no_early (far : 7 ≤ D) (h : ℝ) (u v w z l r : UniformCell2) (a b s : Bool)
    (j : ℕ) (early : j ≤ D) :
    logAt D s (scene h D u v l r a b) j = logAt D s (scene h D w z l r a b) j := by
  have p : spot D s ∈ Outgoing.sheet (Front.height s D) := by
    change Outgoing.station (Front.height s D) 2 = Front.height s D
    simp [Outgoing.station,Outgoing.dz,Optics.tip,c19Coord]
  have e := Readback.earlier (n := D-1) (D := D) (by omega) h u v w z l r a b s
  exact congrFun (congrFun e ⟨spot D s,p⟩) ⟨j, by omega⟩

/-- In particular, the existing local choice bit cannot be a response
to the incoming pair. This uses the actual delayed lab preparations. -/
theorem dial_only (hh : 0 < h) (far : 7 ≤ D) (u v : UniformCell2)
    {l r : UniformCell2} (hl : l ≠ 0) (hr : r ≠ 0) (a b s : Bool) :
    InternalChoice.bit (InternalChoice.view (scene h D u v l r a b) (spot D s) 1) =
      if s then b else a := by
  have e := Outgoing.physical_dials hh far hl hr u v a b
  cases s
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

theorem scale_ne {l : UniformCell2} (hl : l ≠ 0) {t : ℝ} (ne : t ≠ 1) :
    scale l t ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
  have nz : (1:ℂ) - (t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ne)
  exact fun e => mul_ne_zero nz (show l j ≠ 0 from hj) (congrFun e j)

def test (h : ℝ) (D : ℕ) (u l r : UniformCell2) (t : ℝ) (a b s : Bool)
    (v : UniformCell2) := atFirst D (logAt D s (scene h D u v (scale l t) (scale r t) a b))

/-- One common gain outside a finite set works simultaneously at both
centres, for all settings, and every member of any fixed finite library
of possible second inputs. No library member is supplied to the sensor. -/
theorem finite_library (hh : 0 < h) (far : 7 ≤ D) (u l r : UniformCell2)
    (S : Set UniformCell2) (fin : S.Finite) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad, t ≠ 1 ∧
      ∀ a b s, Set.InjOn (test h D u l r t a b s) S := by
  let clash := fun (v w : UniformCell2) (a b s : Bool) =>
    {t : ℝ | v ≠ w ∧ test h D u l r t a b s v = test h D u l r t a b s w}
  have one (v w : UniformCell2) (a b s : Bool) : (clash v w a b s).Finite := by
    by_cases e : v = w
    · simp [clash,e]
    exact (collisions hh far u e l r a b s).subset (fun _ m => m.2)
  let bad := ⋃ v ∈ S, ⋃ w ∈ S, ⋃ a, ⋃ b, ⋃ s, clash v w a b s
  have F : bad.Finite := fin.biUnion fun v _ => fin.biUnion fun w _ =>
    Set.finite_iUnion fun a => Set.finite_iUnion fun b => Set.finite_iUnion (one v w a b)
  refine ⟨insert 1 bad,F.insert _,?_⟩
  intro t ht
  obtain ⟨nt,good⟩ := not_or.mp (show ¬ (t = 1 ∨ t ∈ bad) from ht)
  refine ⟨nt,?_⟩
  intro a b s v hv w hw eq
  by_contra ne
  apply good
  simp only [bad,Set.mem_iUnion]
  exact ⟨v,hv,w,hw,a,b,s,ne,eq⟩

/-- Equality of a single local reading forces equality of the original
signed source record and χ control difference on the admitted family. -/
theorem identifies (hh : 0 < h) (far : 7 ≤ D) (u : UniformCell2)
    {l r : UniformCell2} (hl : l ≠ 0) (hr : r ≠ 0)
    (S : Set UniformCell2) (fin : S.Finite) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad,
      scale l t ≠ 0 ∧ scale r t ≠ 0 ∧
      ∀ a b s v, v ∈ S → ∀ w, w ∈ S →
        test h D u l r t a b s v = test h D u l r t a b s w →
        SharedCorner.record h u v = SharedCorner.record h u w ∧
        SharedCorner.changeC h u v = SharedCorner.changeC h u w := by
  obtain ⟨bad,f,g⟩ := finite_library hh far u l r S fin
  refine ⟨bad,f,?_⟩
  intro t ok
  have q := g t ok
  refine ⟨scale_ne hl q.1,scale_ne hr q.1,?_⟩
  intro a b s v hv w hw e
  rw [q.2 a b s hv hw e]
  exact ⟨rfl,rfl⟩

/-- The same input, its opposite spin and the phase reversed opposite
spin include both signs of the ordered area and its zero. -/
theorem three_signs (hh : 0 < h) (far : 7 ≤ D) {u l r : UniformCell2}
    (hu : u ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∉ bad,
      scale l t ≠ 0 ∧ scale r t ≠ 0 ∧
      ∀ a b s, let F := test h D u l r t a b s
               F u ≠ F (partner u) ∧ F u ≠ F (-partner u) ∧ F (partner u) ≠ F (-partner u) := by
  obtain ⟨bad,f,g⟩ := identifies hh far u hl hr {u,partner u,-partner u} (by simp)
  have Z := SharedCorner.record_self h u
  have N := SharedCorner.record_partner_ne_zero hh hu
  have sign : SharedCorner.record h u (-partner u) = -SharedCorner.record h u (partner u) := by
    simp [SharedCorner.recorded,Exchange.det]
    ring
  refine ⟨bad,f,?_⟩
  intro t ok
  obtain ⟨a1,a2,m⟩ := g t ok
  refine ⟨a1,a2,?_⟩
  intro a b s F
  refine ⟨fun e => N ?_,fun e => N ?_,fun e => N ?_⟩
  · exact (m a b s u (by simp) (partner u) (by simp) e).1.symm.trans Z
  · have eq := (m a b s u (by simp) (-partner u) (by simp) e).1
    rw [Z,sign] at eq
    exact neg_eq_zero.mp eq.symm
  · have eq := (m a b s (partner u) (by simp) (-partner u) (by simp) e).1
    rw [sign] at eq
    exact neg_eq_self.mp eq.symm

end C19Bell.Point
