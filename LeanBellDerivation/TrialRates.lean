import LeanBellDerivation.Repeated

/-! Count actual occurrences in one trajectory. No trial weights,
reset between trials, or division by a missing setting. -/
noncomputable section
namespace C19Bell.Repeated
open InternalChoice LeanEinstein.Stage1 C19Born

def visits (f : History) (N : ℕ) (a b : Bool) :=
  (Finset.range N).filter fun n => settings (later f n) = (a,b)

def Covered (f : History) (N : ℕ) := ∀ a b, (visits f N a b).Nonempty

/-- Counts on a chosen cadence are also covered, since locking holds at
every window. Here all consecutive windows are counted. -/
theorem missing (f : History) (lock : ∀ n, settings (later f n) = (true,true))
    (N : ℕ) : ¬ Covered f N := by
  intro full
  obtain ⟨n,hn⟩ := full false false
  have e := (Finset.mem_filter.mp hn).2
  rw [lock n] at e
  contradiction

theorem exceptional_coverage (h : ℝ) (p q : C19Born.Field) :
    Set.Countable {t : ℝ | ∃ N, Covered (path h p q t) N} := by
  apply (countable_exceptions h p q).mono
  rintro t ⟨N,full⟩
  by_contra out
  exact missing _ (fun n => (locked out n).2) N full

theorem no_open_selection (h : ℝ) (p q : C19Born.Field) {ε : ℝ} (pos : 0 < ε) :
    path h p q 0 = run h p q ∧
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ FreelyEvolves h (path h p q t) ∧
      ∀ N, ¬ Covered (path h p q t) N := by
  obtain ⟨t,lo,hi,live,lock⟩ := no_robust_coverage h p q pos
  exact ⟨by rw [path, blend_zero, blend_zero],t,lo,hi,live,missing _ (fun n => (lock n).2)⟩

/-- The shared information in this test is the binary corner record.
Each side may use any fixed bounded response to it and its own angle. -/
abbrev Response := Bool → Bool → {z : ℝ // |z| ≤ 1}

def output (L R : Response) (s a b : Bool) := (L s a).val * (R s b).val

def rate (f : History) (N : ℕ) (a b : Bool) :=
  (∑ n ∈ visits f N a b, indicator (bit (source (later f n)))) /
    ((visits f N a b).card : ℝ)

def empirical (f : History) (N : ℕ) (L R : Response) (a b : Bool) :=
  (∑ n ∈ visits f N a b, output L R (bit (source (later f n))) a b) /
    ((visits f N a b).card : ℝ)

theorem split (f : History) (N : ℕ) (full : Covered f N) (L R : Response) (a b : Bool) :
    empirical f N L R a b =
      (1 - rate f N a b) * output L R false a b + rate f N a b * output L R true a b := by
  have pos : 0 < ((visits f N a b).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (full a b)
  have term (n : ℕ) : output L R (bit (source (later f n))) a b =
      output L R false a b + indicator (bit (source (later f n))) *
        (output L R true a b - output L R false a b) := by
    cases bit (source (later f n)) <;> simp [indicator]
  unfold empirical rate
  simp only [term, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  field_simp
  ring

theorem output_bound (L R : Response) (s a b : Bool) : |output L R s a b| ≤ 1 := by
  unfold output
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (L s a).property).trans (R s b).property

theorem output_score (L R : Response) (s : Bool) : |score (output L R s)| ≤ 2 :=
  four_numbers (L s false).property (L s true).property (R s false).property (R s true).property

/-- Remove the parts common to all four conditional source frequencies.
The leftover portion has weight at most hi - lo in every cell. -/
theorem spread_bound (f : History) (N : ℕ) (full : Covered f N) (L R : Response)
    {lo hi : ℝ} (hl : 0 ≤ lo) (hh : hi ≤ 1)
    (range : ∀ a b, lo ≤ rate f N a b ∧ rate f N a b ≤ hi) :
    |score (empirical f N L R)| ≤ 2 + 2 * (hi - lo) := by
  let residual := fun a b => empirical f N L R a b -
    ((1-hi) * output L R false a b + lo * output L R true a b)
  have each (a b) : |residual a b| ≤ hi - lo := by
    obtain ⟨p,q⟩ := range a b
    have e : residual a b = (hi - rate f N a b) * output L R false a b +
        (rate f N a b - lo) * output L R true a b := by
      unfold residual
      rw [split f N full]
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q),abs_of_nonneg (sub_nonneg.mpr p)]
    have h₀ := mul_le_of_le_one_right (sub_nonneg.mpr q) (output_bound L R false a b)
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr p) (output_bound L R true a b)
    linarith
  have rest : |score residual| ≤ 4 * (hi - lo) := by
    unfold score
    have e := abs_le.mp (each false false)
    have g := abs_le.mp (each false true)
    have k := abs_le.mp (each true false)
    have j := abs_le.mp (each true true)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : score (empirical f N L R) =
      ((1-hi)*score (output L R false) + lo*score (output L R true)) + score residual := by
    unfold score residual
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) rest).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh), abs_of_nonneg hl]
  linarith [mul_le_mul_of_nonneg_left (output_score L R false) (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left (output_score L R true) hl]

theorem required_spread (f : History) (N : ℕ) (full : Covered f N) (L R : Response)
    {lo hi : ℝ} (hl : 0 ≤ lo) (hh : hi ≤ 1)
    (range : ∀ a b, lo ≤ rate f N a b ∧ rate f N a b ≤ hi)
    (target : 2 * Real.sqrt 2 ≤ |score (empirical f N L R)|) :
    Real.sqrt 2 - 1 ≤ hi - lo := by
  linarith [spread_bound f N full L R hl hh range]

/-- Multiplication by 1 reads one detector's conditional mean. -/
def one : Response := fun _ _ => ⟨1, by norm_num⟩

/-- Pointwise, either the left reading equals its value at false or the
right reading equals its value at true. The product of the two differences
vanishes. This identity survives arbitrary setting-dependent mixtures. -/
theorem binary_identity (f : History) (N : ℕ) (full : Covered f N)
    (L R : Response) (a b : Bool) :
    empirical f N L R a b + (L false a).val * (R true b).val =
      (L false a).val * empirical f N one R a b +
      (R true b).val * empirical f N L one a b := by
  rw [split f N full, split f N full, split f N full]
  simp only [output, one]
  ring

/-- This bound holds for every run length with all four settings, even
when the source is as strongly correlated with the settings as desired.
The only shared label in this readout is the original source bit. -/
theorem bias_bound (f : History) (N : ℕ) (full : Covered f N) (L R : Response)
    {δ : ℝ} (left : ∀ a b, |empirical f N L one a b| ≤ δ)
    (right : ∀ a b, |empirical f N one R a b| ≤ δ) :
    |score (empirical f N L R)| ≤ 2 + 8 * δ := by
  let base := fun a b => (L false a).val * (R true b).val
  let err := fun a b => empirical f N L R a b + base a b
  have bound : |score base| ≤ 2 :=
    four_numbers (L false false).property (L false true).property
      (R true false).property (R true true).property
  have pair (a b) : |err a b| ≤ δ + δ := by
    unfold err base
    rw [binary_identity f N full]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (L false a).property).trans (right a b))
      ((mul_le_of_le_one_left (abs_nonneg _) (R true b).property).trans (left a b))
  have total : |score err| ≤ 8 * δ := by
    unfold score
    have e := abs_le.mp (pair false false)
    have g := abs_le.mp (pair false true)
    have k := abs_le.mp (pair true false)
    have j := abs_le.mp (pair true true)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : score (empirical f N L R) = score err - score base := by
    unfold score err
    ring
  rw [eq, add_comm]
  exact (abs_sub _ _).trans (add_le_add total bound)

/-- The exact singlet has zero local means in each setting pair. -/
theorem singlet_excluded (f : History) (N : ℕ) (full : Covered f N) (L R : Response)
    (left : ∀ a b, empirical f N L one a b = 0)
    (right : ∀ a b, empirical f N one R a b = 0) :
    |score (empirical f N L R)| ≤ 2 ∧ |score (empirical f N L R)| < 2 * Real.sqrt 2 := by
  have e := bias_bound f N full L R (δ := 0)
    (fun a b => by rw [left, abs_zero]) (fun a b => by rw [right, abs_zero])
  rw [mul_zero,add_zero] at e
  exact ⟨e,e.trans_lt above_two⟩

theorem required_bias (f : History) (N : ℕ) (full : Covered f N) (L R : Response)
    {δ : ℝ} (left : ∀ a b, |empirical f N L one a b| ≤ δ)
    (right : ∀ a b, |empirical f N one R a b| ≤ δ)
    (target : 2 * Real.sqrt 2 ≤ |score (empirical f N L R)|) :
    (Real.sqrt 2 - 1) / 4 ≤ δ := by
  linarith [bias_bound f N full L R left right]

open Filter Topology

/-- Waiting arbitrarily long cannot resolve the conflict. Marginal balance
is required only in the limit. No convergence of the source rates is assumed. -/
theorem limit_bound (f : History) (L R : Response) (full : ∀ᶠ N in atTop, Covered f N)
    (left : ∀ a b, Tendsto (fun N => empirical f N L one a b) atTop (𝓝 0))
    (right : ∀ a b, Tendsto (fun N => empirical f N one R a b) atTop (𝓝 0))
    {s : ℝ} (lim : Tendsto (fun N => |score (empirical f N L R)|) atTop (𝓝 s)) :
    s ≤ 2 := by
  by_contra! gt
  let δ := (s - 2) / 16
  have pos : |(0 : ℝ)| < δ := by rw [abs_zero]; unfold δ; linarith
  have l : ∀ᶠ N in atTop, ∀ a b, |empirical f N L one a b| < δ :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((left a b).abs).eventually (gt_mem_nhds pos)
  have r : ∀ᶠ N in atTop, ∀ a b, |empirical f N one R a b| < δ :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      ((right a b).abs).eventually (gt_mem_nhds pos)
  have upper : s ≤ 2 + 8 * δ := by
    apply le_of_tendsto lim
    filter_upwards [full,l,r] with N ok hl hr
    exact bias_bound f N ok L R (fun a b => (hl a b).le) (fun a b => (hr a b).le)
  unfold δ at upper
  linarith

/-- Apply the long-run test to the same eight C19 preparations, now
continued indefinitely instead of being assigned ensemble weights. -/
theorem original_runs {h : ℝ} (hh : 0 < h) {u : LeanDirac.UniformCell2} (hu : u ≠ 0)
    (i : Index) (L R : Response) :
    let f := samples h u i
    FreelyEvolves h f ∧ settings f = i.2 ∧
    ((∀ᶠ N in atTop, Covered f N) →
      (∀ a b, Tendsto (fun N => empirical f N L one a b) atTop (𝓝 0)) →
      (∀ a b, Tendsto (fun N => empirical f N one R a b) atTop (𝓝 0)) →
      ¬ Tendsto (fun N => |score (empirical f N L R)|) atTop (𝓝 (2 * Real.sqrt 2))) := by
  intro f
  have e := readings hh hu i
  exact ⟨e.1,e.2.2.2,fun ok l r lim => above_two.not_ge (limit_bound f L R ok l r lim)⟩

end C19Bell.Repeated
