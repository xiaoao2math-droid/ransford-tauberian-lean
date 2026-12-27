import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Holomorphic right-limit functions and locally uniform convergence
-/
open Set Metric Filter Complex
open scoped Topology
namespace Ransford.Analytic

noncomputable def powerSum (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, c k * z^k

theorem powerSum_summable (c : ℕ → ℂ) (C : ℝ) (hc : ∀ k, ‖c k‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun k => c k * z^k) := by
  apply Summable.of_norm_bounded (g := fun k => C * ‖z‖^k)
  · exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C
  · intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

/-- The bounded coefficient power series is holomorphic on the open disk. -/
theorem powerSum_holomorphic (c : ℕ → ℂ) (C : ℝ) (hc : ∀ k, ‖c k‖ ≤ C) :
    DifferentiableOn ℂ (powerSum c) (ball 0 1) := by
  intro z hz
  have hzr : ‖z‖ < 1 := by simpa using hz
  let r := (‖z‖+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr' : z ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    dsimp [r]
    linarith
  have hd : DifferentiableOn ℂ (powerSum c) (ball 0 r) := by
    apply differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hr.le hr1).mul_left C)
      (fun k => by fun_prop) isOpen_ball
    intro k w hw
    rw [norm_mul, norm_pow]
    have hw' : ‖w‖ ≤ r := (show ‖w‖ < r by simpa using hw).le
    exact mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg _) hw' _) (by positivity)
      ((norm_nonneg _).trans (hc 0))
  exact (hd z hzr').differentiableAt (isOpen_ball.mem_nhds hzr') |>.differentiableWithinAt

/-- Locally uniform convergence of bounded-coefficient series follows
from convergence of every coefficient. -/
theorem powerSum_uniform_closedDisk (c : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (C : ℝ)
    (hc : ∀ j k, ‖c j k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C)
    (hlim : ∀ k, Tendsto (fun j => c j k) atTop (𝓝 (b k)))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun j => powerSum (c j)) (powerSum b) atTop (closedBall 0 r) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hsum : Summable (fun k : ℕ => (2*C)*r^k) :=
    (summable_geometric_of_lt_one hr hr1).mul_left (2*C)
  have hlim' : Tendsto (fun j => ∑' k : ℕ, ‖c j k-b k‖ * r^k) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun j k => ‖c j k-b k‖ * r^k) (g := fun _ => (0 : ℝ)) (bound := fun k : ℕ => (2*C)*r^k)
      hsum (fun k => ?_) ?_
    · simpa using h
    · simpa using ((hlim k).sub_const (b k)).norm.mul_const (r^k)
    · apply Eventually.of_forall
      intro j k
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith [hc j k,hb k])) (pow_nonneg hr _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp hlim') ε he] with j hj z hz
  have hz' : ‖z‖ ≤ r := by simpa using hz
  have hz1 : ‖z‖ < 1 := hz'.trans_lt hr1
  have h1 := powerSum_summable (c j) C (hc j) z hz1
  have h2 := powerSum_summable b C hb z hz1
  have hm : Summable (fun k => ‖c j k-b k‖ * r^k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) ?_ hsum
    intro k
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hc j k,hb k])) (pow_nonneg hr _)
  have hd : Summable (fun k => ‖(c j k-b k)*z^k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (norm_nonneg _)) hm
  rw [dist_comm, dist_eq_norm, powerSum, powerSum, ← h1.tsum_sub h2]
  simp only [← sub_mul]
  apply (norm_tsum_le_tsum_norm hd).trans_lt
  have hbound := hd.tsum_le_tsum (fun k => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (norm_nonneg _)) hm
  rw [Real.dist_eq, sub_zero] at hj
  exact hbound.trans_lt ((le_abs_self _).trans_lt hj)

theorem powerSum_locallyUniform (c : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (C : ℝ)
    (hc : ∀ j k, ‖c j k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C)
    (hlim : ∀ k, Tendsto (fun j => c j k) atTop (𝓝 (b k))) :
    TendstoLocallyUniformlyOn (fun j => powerSum (c j)) (powerSum b) atTop (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  let r := (‖z‖+1)/2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hz2 : z ∈ ball 0 r := by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
  refine ⟨closedBall 0 r, ?_, (Metric.tendstoUniformlyOn_iff.mp
    (powerSum_uniform_closedDisk c b C hc hb hlim r hr hr1)) ε he⟩
  exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz2) ball_subset_closedBall)

end Ransford.Analytic

#print axioms Ransford.Analytic.powerSum_summable
#print axioms Ransford.Analytic.powerSum_holomorphic
#print axioms Ransford.Analytic.powerSum_uniform_closedDisk
#print axioms Ransford.Analytic.powerSum_locallyUniform
