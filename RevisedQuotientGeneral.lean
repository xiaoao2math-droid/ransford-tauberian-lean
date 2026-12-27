import RevisedCorollary

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000

theorem rotated_TaylorInside (a : ℕ → ℂ) (ha : TaylorInside a) (z : ℂ) (hz : ‖z‖ = 1) :
    TaylorInside (rotatedCoeffs a z) := by
  intro r hr hr1
  simpa [rotatedCoeffs,norm_mul,norm_pow,hz] using ha r hr hr1

theorem quotient_TaylorInside_general (a : ℕ → ℂ) (c : ℂ) (ha : TaylorInside a) :
    TaylorInside (quotientCoeffs a c) := by
  intro r hr hr1
  let ρ := (r+1)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  let C := ∑' k : ℕ, ‖a k‖ * ρ^k
  have hC : 0 ≤ C := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)
  have hsum := ha ρ hρ.le hρ1
  have hq (n : ℕ) : ‖quotientCoeffs a c n‖ * ρ^n ≤ ‖c‖ + C := by
    calc
      _ ≤ (‖c‖ + ∑ k ∈ Finset.range (n+1), ‖a k‖) * ρ^n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le _)
        unfold quotientCoeffs S_N Ransford.partialSum
        apply (norm_sub_le _ _).trans
        apply add_le_add_right
        simpa using norm_sum_le (Finset.range (n+1)) (fun k => a k * (1:ℂ)^k)
      _ = ‖c‖ * ρ^n + ∑ k ∈ Finset.range (n+1), ‖a k‖ * ρ^n := by rw [add_mul,Finset.sum_mul]
      _ ≤ ‖c‖ + ∑ k ∈ Finset.range (n+1), ‖a k‖ * ρ^k := by
        apply add_le_add
        · exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.le hρ1.le)
        · apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le (by simpa using Finset.mem_range.mp hk : k ≤ n)) (norm_nonneg _)
      _ ≤ ‖c‖ + C := add_le_add_right (hsum.sum_le_tsum _ (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))) _
  have hg := (summable_geometric_of_lt_one (div_nonneg hr hρ.le) ((div_lt_one hρ).mpr hrρ)).mul_left (‖c‖+C)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) _ hg
  intro n
  have he : ‖quotientCoeffs a c n‖ * r^n = (‖quotientCoeffs a c n‖ * ρ^n) * (r/ρ)^n := by
    rw [mul_assoc,← mul_pow,show ρ * (r/ρ) = r by field_simp]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hq n) (pow_nonneg (div_nonneg hr hρ.le) _)

theorem quotient_F_general (a : ℕ → ℂ) (c : ℂ) (ha : TaylorInside a)
    (z : ℂ) (hz : ‖z‖ < 1) :
    F (quotientCoeffs a c) 0 z = (F a 0 z-c)/(z-1) := by
  let q := quotientCoeffs a c
  have hqnorm := quotient_TaylorInside_general a c ha ‖z‖ (norm_nonneg _) hz
  have hqsum : Summable (fun n : ℕ => q n*z^n) := by
    apply hqnorm.of_norm_bounded
    intro n
    rw [norm_mul,norm_pow]
  have hasum : Summable (fun n : ℕ => a n*z^n) := by
    apply (ha ‖z‖ (norm_nonneg _) hz).of_norm_bounded
    intro n
    rw [norm_mul,norm_pow]
  have hshift : Summable (fun n : ℕ => q n*z^(n+1)) := by
    have he (n : ℕ) : q n*z^(n+1) = (q n*z^n)*z := by rw [pow_succ,mul_assoc]
    simp_rw [he]
    exact hqsum.mul_right _
  have htail : Summable (fun n : ℕ => q (n+1)*z^(n+1)) :=
    hqsum.comp_injective Nat.succ_injective
  have hdiff (n : ℕ) : q n*z^(n+1)-q (n+1)*z^(n+1) = a (n+1)*z^(n+1) := by
    have he := quotientCoeffs_succ a c n
    change q (n+1)-q n = -a (n+1) at he
    rw [← sub_mul,show q n-q (n+1) = a (n+1) by linear_combination -he]
  have hq0 : q 0 = c-a 0 := by simp [q,quotientCoeffs,S_N,Ransford.partialSum]
  have hz1 : z-1 ≠ 0 := by
    intro h
    have hz' : z = 1 := sub_eq_zero.mp h
    rw [hz',norm_one] at hz
    exact (lt_irrefl _ hz)
  apply (eq_div_iff hz1).mpr
  change (∑' n : ℕ, q (0+n)*z^n)*(z-1) = (∑' n : ℕ, a (0+n)*z^n)-c
  simp only [Nat.zero_add]
  calc
    (∑' n : ℕ, q n*z^n)*(z-1) =
      (∑' n : ℕ, q n*z^(n+1)) - (q 0 + ∑' n : ℕ, q (n+1)*z^(n+1)) := by
      rw [show (∑' n : ℕ, q n*z^(n+1)) = (∑' n : ℕ, q n*z^n)*z by rw [← tsum_mul_right]; apply tsum_congr; intro n; rw [pow_succ]; ring,
        show (q 0 + ∑' n : ℕ, q (n+1)*z^(n+1)) = ∑' n : ℕ, q n*z^n by
          simpa using hqsum.tsum_eq_zero_add.symm]
      ring
    _ = (∑' n : ℕ, a (n+1)*z^(n+1))-q 0 := by
      rw [← show (∑' n : ℕ, q n*z^(n+1))-(∑' n : ℕ, q (n+1)*z^(n+1)) =
        ∑' n : ℕ, a (n+1)*z^(n+1) by rw [← hshift.tsum_sub htail]; simp_rw [hdiff]]
      ring
    _ = (∑' n : ℕ, a n*z^n)-c := by
      have hs : (∑' n : ℕ, a n*z^n) = a 0 + ∑' n : ℕ, a (n+1)*z^(n+1) := by
        simpa using hasum.tsum_eq_zero_add
      rw [hs,hq0]
      ring


end Ransford.Manuscript
#print axioms Ransford.Manuscript.quotient_F_general
