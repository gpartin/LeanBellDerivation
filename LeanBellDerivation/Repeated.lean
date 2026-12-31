import LeanBellDerivation.ResponsePolynomial

/-! Robustness of repeated exact-zero selectors on a single history. -/
noncomputable section
namespace C19Bell.Repeated
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open Stage1Native Stage1Native.SharedAction InternalChoice
open C19Born.Optics (tip)

def flat (v : C3) : C19Born.Field := ⟨fun _ => v, fun _ => ![0,0,19]⟩

def first := flat ![1,0,0]
def second := flat ![0,1,0]
def reference (h : ℝ) := run h first second

theorem uniform_cell (h : ℝ) (n : ℕ) (x y : Site) :
    cell (reference h n) x = cell (reference h n) y := by
  have e : reference h n = Whole.shift (x-y) (reference h n) :=
    Whole.translated (f := reference h) (free _ _ _) (x-y) n
  have eq := congrArg (fun z => cell z x) e
  simpa only [cell, Whole.shift, sub_sub_cancel] using eq

theorem zero_area (h : ℝ) (n : ℕ) (x : Site) : areaLap (reference h n) x = 0 := by
  funext j
  simp only [areaLap, lap, scalarC19Laplacian, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro d _
  have e := uniform_cell h n (infiniteGeometry.neighbor x d) x
  simp only [cell, Prod.mk.injEq] at e
  unfold LeanEinstein.Stage1.InfiniteDynamics.W
  simp [e.1,e.2]

/-- No constancy of χ or of the densities is required. At each site the
remaining matter acceleration is parallel to the current matter vector. -/
theorem flat_memory (h : ℝ) (n : ℕ) (x : Site) :
    Arrival.memory (reference h n) (reference h (n+1)) x = 1 := by
  induction n with
  | zero =>
    change (1:ℂ)*1 - 0*0 = 1
    ring
  | succ n ih =>
    have step : reference h (n+2) =
        C19Born.next h (reference h n) (reference h (n+1)) := by rw [reference,run,LeanEinstein.Stage1.InfiniteDynamics.evolve]
    rw [step]
    unfold Arrival.memory at *
    simp only [wedge, C19Born.next, advance, gradP, zero_area, c3Add,
      c3ScaleReal, adj, Pi.zero_apply, mul_zero, sub_zero]
    rw [← ih]
    simp only [wedge]
    ring

def blend (p q : C19Born.Field) (t : ℝ) : C19Born.Field :=
  ⟨fun x j => p.psi x j + (t:ℂ) * (q.psi x j - p.psi x j),
   fun x j => p.chi x j + (t:ℂ) * (q.chi x j - p.chi x j)⟩

theorem blend_zero (p q : C19Born.Field) : blend p q 0 = p := by
  apply (State.mk.injEq ..).mpr
  constructor <;> funext x j <;> simp

theorem blend_one (p q : C19Born.Field) : blend p q 1 = q := by
  apply (State.mk.injEq ..).mpr
  constructor <;> funext x j <;> simp

theorem blend_poly (p q : C19Born.Field) : FieldPoly (blend p q) := by
  constructor <;> intro x j <;> exact (Poly.const _).add (Poly.line.mul (Poly.const _))

def path (h : ℝ) (p q : C19Born.Field) (t : ℝ) :=
  run h (blend p first t) (blend q second t)

def hits (h : ℝ) (p q : C19Born.Field) (x : Site) (n : ℕ) :=
  {t : ℝ | Arrival.memory (path h p q t n) (path h p q t (n+1)) x = 0}

theorem finite_hits (h : ℝ) (p q : C19Born.Field) (x : Site) (n : ℕ) :
    (hits h p q x n).Finite := by
  have a (j) := (run_poly h (blend_poly p first) (blend_poly q second) j).1 x
  apply (wedge_poly (a n) (a (n+1)) 0).finite_zeros
  change Arrival.memory (path h p q 1 n) (path h p q 1 (n+1)) x ≠ 0
  unfold path
  rw [blend_one, blend_one]
  exact (flat_memory h n x).trans_ne one_ne_zero

def exceptions (h : ℝ) (p q : C19Born.Field) :=
  ⋃ x : Site, ⋃ n : ℕ, hits h p q x n

theorem countable_exceptions (h : ℝ) (p q : C19Born.Field) :
    (exceptions h p q).Countable :=
  Set.countable_iUnion fun x => Set.countable_iUnion fun n => (finite_hits h p q x n).countable

theorem avoid (e : Set ℝ) (he : e.Countable) {ε : ℝ} (pos : 0 < ε) :
    ∃ t : ℝ, t ∉ e ∧ 0 < t ∧ t < ε := by
  let _ : Countable e := he.to_subtype
  have d : Dense (⋂ x : e, ({x.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl)
      (fun _ => dense_compl_singleton _)
  obtain ⟨t,ht,mem⟩ := d.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr pos)
  exact ⟨t, fun a => (Set.mem_iInter.mp ht ⟨t,a⟩) rfl, mem⟩

def later (f : History) (n : ℕ) : History := fun j => f (n+j)

theorem locked {h : ℝ} {p q : C19Born.Field} {t : ℝ} (ht : t ∉ exceptions h p q) (n : ℕ) :
    let f := later (path h p q t) n
    bit (source f) = true ∧ settings f = (true,true) := by
  intro f
  have hi (x : Site) (s : ℕ) : bit (view f x s) = true := by
    apply decide_eq_true
    have nz : t ∉ hits h p q x (n+(s+2)) :=
      fun e => ht (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨_,e⟩⟩)
    exact nz
  exact ⟨hi _ _,congrArg₂ Prod.mk (hi _ _) (hi _ _)⟩

/-- Arbitrarily close along the indicated line, all windows of one
uninterrupted solution return just one setting pair. -/
theorem no_robust_coverage (h : ℝ) (p q : C19Born.Field) {ε : ℝ} (pos : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ FreelyEvolves h (path h p q t) ∧
      ∀ n, bit (source (later (path h p q t) n)) = true ∧
        settings (later (path h p q t) n) = (true,true) := by
  obtain ⟨t,ht,lo,hi⟩ := avoid _ (countable_exceptions h p q) pos
  exact ⟨t,lo,hi,free _ _ _,locked ht⟩

end C19Bell.Repeated
