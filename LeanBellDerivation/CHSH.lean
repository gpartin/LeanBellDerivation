import LeanBellDerivation.Cone

/-! Compare four experiments with common preparation weights and local records. -/
noncomputable section
namespace C19Bell
open LeanEinstein.Stage1 C19Born

def score (E : Bool → Bool → ℝ) : ℝ :=
  E false false + E false true + E true false - E true true

theorem four_numbers {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a*c + a*d + b*c - b*d| ≤ 2 := by
  have aux : |c+d| + |c-d| ≤ 2 := by
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  rw [show a*c + a*d + b*c - b*d = a*(c+d) + b*(c-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)).trans aux

/-- No change to either starting layer anywhere in the other lab's past.
The two past regions may overlap and the source may correlate them arbitrarily. -/
structure Trial (n : ℕ) (A B : Set Site) where
  first : Bool → Bool → C19Born.Field
  second : Bool → Bool → C19Born.Field
  left : ∀ a b x, x ∈ A → ∀ y, Past n x y →
    cell (first a b) y = cell (first a false) y ∧
    cell (second a b) y = cell (second a false) y
  right : ∀ a b x, x ∈ B → ∀ y, Past n x y →
    cell (first a b) y = cell (first false b) y ∧
    cell (second a b) y = cell (second false b) y

/-- Outputs in [-1,1] include binary signs, fractional responses and zero for a tie. -/
abbrev Meter (n : ℕ) (zone : Set Site) :=
  Bool → Trace n zone → {r : ℝ // |r| ≤ 1}

variable {n : ℕ} {A B : Set Site}

/-- Concrete sufficient condition. The left choice can change both initial layers
inside A, and likewise for B. The source outside the labs can be arbitrary. -/
def Trial.ofRegions (p q : Bool → Bool → C19Born.Field)
    (apart : ∀ x ∈ A, ∀ y ∈ B, ∃ j, x j + (n : ℤ) < y j)
    (onlyB : ∀ a b y, y ∉ B →
      cell (p a b) y = cell (p a false) y ∧ cell (q a b) y = cell (q a false) y)
    (onlyA : ∀ a b x, x ∉ A →
      cell (p a b) x = cell (p false b) x ∧ cell (q a b) x = cell (q false b) x) :
    Trial n A B where
  first := p
  second := q
  left a b x hx y path := by
    apply onlyB
    intro hy
    obtain ⟨j, hj⟩ := apart x hx y hy
    exact (not_lt_of_ge (axis_bound path j).2) hj
  right a b y hy x path := by
    apply onlyA
    intro hx
    obtain ⟨j, hj⟩ := apart x hx y hy
    have := (axis_bound path j).1
    omega

def Trial.history (t : Trial n A B) (h : ℝ) (a b : Bool) :=
  run h (t.first a b) (t.second a b)

theorem Trial.free_history (t : Trial n A B) (h : ℝ) (a b : Bool) :
    FreelyEvolves h (t.history h a b) := free _ _ _

theorem Trial.separated (t : Trial n A B) (h : ℝ) (a b : Bool) :
    traceAt n A (t.history h a b) = traceAt n A (t.history h a false) ∧
    traceAt n B (t.history h a b) = traceAt n B (t.history h false b) := by
  constructor
  · apply trace_eq (t.free_history h a b) (t.free_history h a false)
    intro x hx y hy
    simpa only [history, run, LeanEinstein.Stage1.InfiniteDynamics.evolve] using t.left a b x hx y hy
  · apply trace_eq (t.free_history h a b) (t.free_history h false b)
    intro x hx y hy
    simpa only [history, run, LeanEinstein.Stage1.InfiniteDynamics.evolve] using t.right a b x hx y hy

/-- Both readings are taken from one and the same free history per setting pair. -/
def product (h : ℝ) (t : Trial n A B) (L : Meter n A) (R : Meter n B)
    (a b : Bool) : ℝ :=
  let f := t.history h a b
  (L a (traceAt n A f)).val * (R b (traceAt n B f)).val

theorem trial_bound (h : ℝ) (t : Trial n A B) (L : Meter n A) (R : Meter n B) :
    |score (product h t L R)| ≤ 2 := by
  have reduce (a b : Bool) : product h t L R a b =
      (L a (traceAt n A (t.history h a false))).val *
      (R b (traceAt n B (t.history h false b))).val := by
    unfold product
    dsimp only
    rw [(t.separated h a b).1, (t.separated h a b).2]
  simp only [score, reduce]
  exact four_numbers (L false (traceAt n A (t.history h false false))).property
    (L true (traceAt n A (t.history h true false))).property
    (R false (traceAt n B (t.history h false false))).property
    (R true (traceAt n B (t.history h false true))).property

variable {ι : Type} [Fintype ι]

def correlations (h : ℝ) (t : ι → Trial n A B) (L : Meter n A) (R : Meter n B)
    (w : ι → ℝ) (a b : Bool) := ∑ i, w i * product h (t i) L R a b

/-- One normalized set of weights for all four choices, with no postselection. -/
theorem native_bound (h : ℝ) (t : ι → Trial n A B) (L : Meter n A) (R : Meter n B)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    |score (correlations h t L R w)| ≤ 2 := by
  have eq : score (correlations h t L R w) =
      ∑ i, w i * score (product h (t i) L R) := by
    simp only [score, correlations, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (trial_bound h (t i) L R) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, total, one_mul]

end C19Bell
