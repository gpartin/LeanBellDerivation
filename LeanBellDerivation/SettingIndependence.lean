import LeanBellDerivation.InternalChoice

/-! Independence is a property of how free histories are sampled.
The two finite samples below are counterexamples to necessity, not a
probability law added to V3.7. -/
noncomputable section
namespace C19Bell.InternalChoice
open C19Born LeanEinstein.Stage1
open LeanDirac (UniformCell2)

def indicator (b : Bool) : ℝ := if b then 1 else 0

/-- Event factorization, with the same average on both sides. -/
def Independent {Ω X Y : Type} (avg : (Ω → ℝ) → ℝ) (x : Ω → X) (y : Ω → Y) : Prop :=
  ∀ (p : X → Bool) (q : Y → Bool),
    avg (fun i => indicator (p (x i)) * indicator (q (y i))) =
      avg (fun i => indicator (p (x i))) * avg (fun i => indicator (q (y i)))

/-- A nontrivial local choice cannot be independent of the *entire*
two-layer universe containing the selector. This applies to any event
of any deterministic readout and arbitrary sampling of free histories. -/
theorem global_dependence {Ω Y : Type} {h : ℝ} (s : ℕ) (f : Ω → History)
    (live : ∀ i, FreelyEvolves h (f i)) (pick : History → Y) (test : Y → Bool)
    (avg : (Ω → ℝ) → ℝ) :
    let x := fun i => (f i s, f i (s+1))
    let y := fun i => pick (fun j => f i (s+j))
    let p := avg (fun i => indicator (test (y i)))
    0 < p → p < 1 → ¬ Independent avg x y := by
  intro x y p hp hq ind
  let past := fun m : SharedMemory.Snapshot => test (pick (run h m.1 m.2))
  have e (i) : past (x i) = test (y i) :=
    congrArg test (determined pick s (live i)).symm
  have sq (b) : indicator b * indicator b = indicator b := by cases b <;> norm_num [indicator]
  have k := ind past test
  simp only [e, sq] at k
  exact (ne_of_lt (mul_lt_of_lt_one_right hp hq)) k.symm

abbrev Index := Bool × Bool × Bool

/-- Same eight histories in both samples. The second sample counts
each parity match three times and each mismatch once. -/
def equalSample (F : Index → ℝ) : ℝ :=
  (F (false,false,false) + F (false,false,true) +
   F (false,true,false) + F (false,true,true) +
   F (true,false,false) + F (true,false,true) +
   F (true,true,false) + F (true,true,true)) / 8

def paritySample (F : Index → ℝ) : ℝ :=
  (3 * F (false,false,false) + F (false,false,true) +
   F (false,true,false) + 3 * F (false,true,true) +
   F (true,false,false) + 3 * F (true,false,true) +
   3 * F (true,true,false) + F (true,true,true)) / 16

def samples (h : ℝ) (u : UniformCell2) (i : Index) :=
  world h u i.1 i.2.1 i.2.2

variable {h : ℝ} {u : UniformCell2}

theorem readings (hh : 0 < h) (hu : u ≠ 0) (i : Index) :
    FreelyEvolves h (samples h u i) ∧
    source (samples h u i) = signal h u i.1 ∧ bit (source (samples h u i)) = i.1 ∧
    settings (samples h u i) = i.2 :=
  let e := four_choices hh hu i.1 i.2.1 i.2.2
  ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩

theorem independent_sample (hh : 0 < h) (hu : u ≠ 0) :
    Independent equalSample (fun i => source (samples h u i))
      (fun i => settings (samples h u i)) := by
  intro p q
  simp only [equalSample, fun i => (readings hh hu i).2.1,
    fun i => (readings hh hu i).2.2.2]
  ring

/-- Both samples have the same source distribution and the same uniform
joint settings. These are equalities for every test of either marginal. -/
theorem same_marginals (hh : 0 < h) (hu : u ≠ 0) (p : View → ℝ) (q : Bool × Bool → ℝ) :
    let X := fun i => p (source (samples h u i))
    let Y := fun i => q (settings (samples h u i))
    equalSample X = paritySample X ∧
    equalSample X = (p (signal h u false) + p (signal h u true)) / 2 ∧
    equalSample Y = paritySample Y ∧
    equalSample Y = (q (false,false) + q (false,true) + q (true,false) + q (true,true)) / 4 := by
  simp only [equalSample, paritySample, fun i => (readings hh hu i).2.1,
    fun i => (readings hh hu i).2.2.2]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def different (x : Bool × Bool) := xor x.1 x.2

theorem joint_rates (hh : 0 < h) (hu : u ≠ 0) :
    let X := fun i => indicator (bit (source (samples h u i)))
    let Y := fun i => indicator (different (settings (samples h u i)))
    equalSample (fun i => X i * Y i) = 1/4 ∧
    paritySample (fun i => X i * Y i) = 3/8 ∧
    paritySample X = 1/2 ∧ paritySample Y = 1/2 := by
  simp only [equalSample, paritySample, fun i => (readings hh hu i).2.2.1,
    fun i => (readings hh hu i).2.2.2]
  norm_num [different, indicator, xor]

theorem dependent_sample (hh : 0 < h) (hu : u ≠ 0) :
    ¬ Independent paritySample (fun i => source (samples h u i))
      (fun i => settings (samples h u i)) := by
  intro ind
  obtain ⟨_,xy,x,y⟩ := joint_rates hh hu
  have bad := ind bit different
  rw [xy,x,y] at bad
  norm_num at bad

/-- In one and the same balanced sample, the two later settings are
independent of the full four-layer source trace and dependent on the
complete initial state. The other sample changes only the frequencies
with which the very same solutions occur. -/
theorem distinction (hh : 0 < h) (hu : u ≠ 0) :
    let f := samples h u
    let S := fun i => source (f i)
    let D := fun i => settings (f i)
    (∀ i, FreelyEvolves h (f i)) ∧
    Independent equalSample S D ∧
    ¬ Independent equalSample (fun i => (f i 0, f i 1)) D ∧
    ¬ Independent paritySample S D := by
  intro f S D
  have live (i) : FreelyEvolves h (f i) := (readings hh hu i).1
  have rate : equalSample (fun i => indicator (different (D i))) = 1/2 := by
    have same := (same_marginals hh hu (fun _ => 0) (fun z => indicator (different z))).2.2.1
    exact same.trans (joint_rates hh hu).2.2.2
  refine ⟨live, independent_sample hh hu, ?_, dependent_sample hh hu⟩
  have dep := global_dependence 0 f live settings different equalSample
  simp only [Nat.zero_add] at dep
  exact dep (by change 0 < equalSample (fun i => indicator (different (D i))); rw [rate]; norm_num)
    (by change equalSample (fun i => indicator (different (D i))) < 1; rw [rate]; norm_num)

end C19Bell.InternalChoice
