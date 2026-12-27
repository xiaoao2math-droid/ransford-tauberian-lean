import RansfordSupport
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Set Filter Complex MeasureTheory
open scoped Topology
namespace Ransford.Wiener
open Ransford.Support
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 800000

noncomputable def normsum (f : Angle → ℂ) : ℝ := ∑' k : ℤ, ‖AddCircle.fourierCoeff f k‖

theorem coef_summable (φ : Test) : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ k‖) := by
  refine (test_summable φ).comp_injective neg_injective |>.congr ?_
  intro k
  simp only [Function.comp_apply, neg_neg]

theorem Fourier_recover (φ : Test) (x : Angle) :
    (∑' k : ℤ, AddCircle.fourierCoeff φ k * AddCircle.fourier k x) = φ x := by
  let f : C(Angle, ℂ) := ⟨φ, φ.cont⟩
  have h : Summable (AddCircle.fourierCoeff f) := (coef_summable φ).of_norm
  simpa [smul_eq_mul, f] using (AddCircle.hasSum_fourier_series_apply_of_summable h x).tsum_eq

theorem coef_mul (φ ψ : Test) (k : ℤ) :
    AddCircle.fourierCoeff (testMul φ ψ) k =
      ∑' j : ℤ, AddCircle.fourierCoeff φ j * AddCircle.fourierCoeff ψ (k-j) := by
  let c : ℤ → ℂ := AddCircle.fourierCoeff φ
  let γ : Angle → ℂ := fun x => AddCircle.fourier (-k) x * ψ x
  have hg : Continuous γ := (AddCircle.fourier (-k)).continuous.mul ψ.cont
  have he := RansfordFourier.circlePair_integral_series c γ (coef_summable φ) hg
  have h₁ : RansfordFourier.circlePair c γ = AddCircle.fourierCoeff (testMul φ ψ) k := by
    rw [he]
    unfold AddCircle.fourierCoeff
    apply integral_congr_ae
    filter_upwards [] with x
    change (∑' j : ℤ, c j * AddCircle.fourier j x) * γ x = AddCircle.fourier (-k) x * (φ x * ψ x)
    rw [show (∑' j : ℤ, c j * AddCircle.fourier j x) = φ x from Fourier_recover φ x]
    change φ x * (AddCircle.fourier (-k) x * ψ x) = AddCircle.fourier (-k) x * (φ x * ψ x)
    ring
  rw [← h₁, RansfordFourier.circlePair, RansfordFourier.coeffPair]
  apply tsum_congr
  intro j
  unfold γ c
  rw [RansfordFourier.fourierCoeff_character_mul]
  congr 1
  ring

/-- Nonnegative convolution bounded by the product of the sums.
We prove this with finite partial sums, rather than elaborate the
double series and a shear equivalence in a single step. -/
theorem conv_bound (a b : ℤ → ℝ) (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ k, 0 ≤ a k) (hb₀ : ∀ k, 0 ≤ b k) :
    Summable (fun k : ℤ => ∑' j : ℤ, a j * b (k-j)) ∧
    (∑' k : ℤ, ∑' j : ℤ, a j * b (k-j)) ≤ (∑' j, a j) * (∑' j, b j) := by
  have hcol (k : ℤ) : Summable (fun j : ℤ => a j * b (k-j)) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (ha₀ j) (hb₀ _)) ?_ (ha.mul_right (∑' i, b i))
    intro j
    exact mul_le_mul_of_nonneg_left (hb.le_tsum (k-j) (fun i _ => hb₀ i)) (ha₀ j)
  have hnon : ∀ k : ℤ, 0 ≤ ∑' j : ℤ, a j * b (k-j) := fun _ => tsum_nonneg (fun j => mul_nonneg (ha₀ j) (hb₀ _))
  have hfin (s : Finset ℤ) : ∑ k ∈ s, (∑' j : ℤ, a j * b (k-j)) ≤ (∑' j, a j) * (∑' j, b j) := by
    rw [← Summable.tsum_finsetSum (fun k _ => hcol k), ← tsum_mul_right]
    have hsum : Summable (fun j : ℤ => ∑ k ∈ s, a j * b (k-j)) :=
      by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hcol i).add ih
    apply hsum.tsum_le_tsum ?_ (ha.mul_right _)
    intro j
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left ?_ (ha₀ j)
    have hinj : Set.InjOn (fun k : ℤ => k-j) ↑s := by
      intro i hi k hk he
      change i-j = k-j at he
      omega
    rw [← Finset.sum_image hinj]
    exact hb.sum_le_tsum _ (fun i _ => hb₀ i)
  exact ⟨summable_of_sum_le hnon hfin, Real.tsum_le_of_sum_le hnon hfin⟩

theorem convolution_norm_bound (a b c : ℤ → ℂ)
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖))
    (hc : Summable (fun k => ‖c k‖))
    (hconv : ∀ k, c k = ∑' j : ℤ, a j * b (k-j)) :
    (∑' k, ‖c k‖) ≤ (∑' k, ‖a k‖)*(∑' k, ‖b k‖) := by
  have hab := conv_bound (fun k => ‖a k‖) (fun k => ‖b k‖) ha hb
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcol (k : ℤ) : Summable (fun j : ℤ => ‖a j * b (k-j)‖) := by
    have hB : ∀ j : ℤ, ‖b (k-j)‖ ≤ ∑' i, ‖b i‖ := fun j =>
      hb.le_tsum (k-j) (fun _ _ => norm_nonneg _)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha.mul_right (∑' i, ‖b i‖))
    intro j
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
  have hbound (k : ℤ) : ‖c k‖ ≤ ∑' j : ℤ, ‖a j‖*‖b (k-j)‖ := by
    rw [hconv]
    simpa only [norm_mul] using norm_tsum_le_tsum_norm (hcol k)
  exact (hc.tsum_le_tsum hbound hab.1).trans hab.2

theorem normsum_mul (φ ψ : Test) : normsum (testMul φ ψ) ≤ normsum φ * normsum ψ :=
  convolution_norm_bound _ _ _ (coef_summable φ) (coef_summable ψ)
    (coef_summable (testMul φ ψ)) (coef_mul φ ψ)

theorem normsum_nonneg (f : Angle → ℂ) : 0 ≤ normsum f := tsum_nonneg (fun _ => norm_nonneg _)

theorem normsum_pointwise (φ : Test) (x : Angle) : ‖φ x‖ ≤ normsum φ := by
  rw [← Fourier_recover φ x]
  have h : Summable (fun k => ‖AddCircle.fourierCoeff φ k * AddCircle.fourier k x‖) := by
    simpa only [norm_mul, show ∀ k : ℤ, ‖AddCircle.fourier k x‖ = 1 from fun _ => Circle.norm_coe _, mul_one] using coef_summable φ
  simpa only [normsum, norm_mul, show ∀ k : ℤ, ‖AddCircle.fourier k x‖ = 1 from fun _ => Circle.norm_coe _, mul_one] using norm_tsum_le_tsum_norm h

theorem pairing_normsum (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (φ : Test) :
    ‖pairing b φ‖ ≤ C * normsum φ := by
  have h := RansfordFourier.coeffPair_bound b (fun k => AddCircle.fourierCoeff φ (-k)) C hb (test_summable φ)
  unfold pairing RansfordFourier.circlePair normsum
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => ‖AddCircle.fourierCoeff φ k‖)]
  exact h

end Ransford.Wiener
#print axioms Ransford.Wiener.coef_summable
#print axioms Ransford.Wiener.Fourier_recover
#print axioms Ransford.Wiener.coef_mul
#print axioms Ransford.Wiener.conv_bound
#print axioms Ransford.Wiener.normsum_mul
#print axioms Ransford.Wiener.normsum_nonneg
#print axioms Ransford.Wiener.normsum_pointwise
#print axioms Ransford.Wiener.pairing_normsum
