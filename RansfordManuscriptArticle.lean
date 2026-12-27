import RansfordManuscriptAbel
import RansfordManuscriptTrace
import RansfordExampleSingularSet

/-!
# Exact manuscript-facing statements

The manuscript uses inclusive partial sums S_N. The internal verified
lemmas use the number of terms of the sum; S_N = partialSum a (N+1).
The names below expose the inclusive convention and the exact
radius-one/actual-singular-set assumptions of the manuscript.
-/
open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def S_N (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  Ransford.partialSum a (N+1) z

def TaylorInside (a : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k)

def TaylorRadiusOne (a : ℕ → ℂ) : Prop :=
  TaylorInside a ∧ ∀ r : ℝ, 1 < r → ¬ Summable (fun k : ℕ => ‖a k‖ * r^k)

def RegularAt (a : ℕ → ℂ) (x : Ransford.Support.Angle) : Prop :=
  ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
    DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)

theorem inclusive_bound_equivalence (a : ℕ → ℂ) (z : ℂ) :
    (∃ M : ℝ, ∀ N, ‖S_N a N z‖ ≤ M) ↔
    (∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n z‖ ≤ M) := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M,?_⟩
    intro n
    cases n with
    | zero =>
      simp [Ransford.partialSum]
      exact (norm_nonneg _).trans (hM 0)
    | succ N => exact hM N
  · rintro ⟨M,hM⟩
    exact ⟨M,fun N => hM (N+1)⟩

/-- Theorem 1.1 with precisely the notation and assumptions of the paper. -/
theorem theorem_1_1_inclusive (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hregular : ∀ x ∉ E, RegularAt a x) :
    Tendsto a atTop (𝓝 0) :=
  theorem_1_1 a E hE ha (fun x hx => (inclusive_bound_equivalence a _).mp (hbounded x hx)) hregular

/-- Corollary 1.2, uniform convergence on an arbitrary compact regular
arc, with the exact singular-set and radius-one hypotheses. -/
theorem corollary_1_2_inclusive (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (ha : TaylorRadiusOne a)
    (hsingular : ∀ x, x ∉ E ↔ RegularAt a x)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (I : Set Ransford.Support.Angle) (hI : IsCompact I) (hIE : I ⊆ Eᶜ) :
    TendstoUniformlyOn (fun N x => S_N a N (ζ x)) (circleBoundary a) atTop I :=
  corollary_1_2_original a E hE ha.1
    (fun x hx => (inclusive_bound_equivalence a _).mp (hbounded x hx))
    (fun x hx => (hsingular x).mp hx) I hI hIE

/-- Elementary implication in the introduction: convergence at one
unit-circle point implies coefficient decay. -/
theorem convergence_forces_coeff_decay (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) (ℓ : ℂ)
    (h : Tendsto (fun N => S_N a N z) atTop (𝓝 ℓ)) :
    Tendsto a atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => S_N a (n+1) z - S_N a n z) atTop (𝓝 0) := by
    simpa using (h.comp (tendsto_add_atTop_nat 1)).sub h
  have hn := ht.norm
  rw [norm_zero] at hn
  apply (tendsto_add_atTop_iff_nat (f := fun n => ‖a n‖) 1).mp
  apply hn.congr'
  apply Eventually.of_forall
  intro n
  have he : S_N a (n+1) z - S_N a n z = a (n+1)*z^(n+1) := by
    unfold S_N Ransford.partialSum
    rw [Finset.sum_range_succ]
    ring
  change ‖S_N a (n+1) z - S_N a n z‖ = ‖a (n+1)‖
  rw [he,norm_mul,norm_pow,hz,one_pow,mul_one]

end Ransford.Manuscript
#print axioms Ransford.Manuscript.inclusive_bound_equivalence
#print axioms Ransford.Manuscript.theorem_1_1_inclusive
#print axioms Ransford.Manuscript.corollary_1_2_inclusive

#print axioms Ransford.Manuscript.convergence_forces_coeff_decay
