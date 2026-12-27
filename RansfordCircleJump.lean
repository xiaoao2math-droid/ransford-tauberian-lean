import RansfordRightLimit
import RansfordSupport

/-!
# Real radial jump equals the Poisson series of the right-limit distribution
-/
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Ransford.Analytic
open RansfordFourier

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev Angle := AddCircle (2*Real.pi)

noncomputable def radialCircle (t : ℝ) (x : Angle) : ℂ :=
  (Real.exp (-t) : ℂ) * AddCircle.fourier 1 x

theorem radialCircle_ne (t : ℝ) (x : Angle) : radialCircle t x ≠ 0 := by
  unfold radialCircle
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)

theorem radialCircle_norm (t : ℝ) (x : Angle) : ‖radialCircle t x‖ = Real.exp (-t) := by
  rw [radialCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h : ‖AddCircle.fourier 1 x‖ = 1 := Circle.norm_coe _
  rw [h, mul_one]

theorem radialCircle_coe (t x : ℝ) : radialCircle t (x : Angle) = Ransford.Shift.radial t x := by
  unfold radialCircle Ransford.Shift.radial
  rw [AddCircle.fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem inverse_radialCircle_neg (t : ℝ) (x : Angle) :
    (radialCircle (-t) x)⁻¹ = (Real.exp (-t) : ℂ) * AddCircle.fourier (-1) x := by
  have hch : AddCircle.fourier (-1) x = (AddCircle.fourier 1 x)⁻¹ := by
    have hne : AddCircle.fourier (T := 2*Real.pi) 1 x ≠ 0 := Circle.coe_ne_zero _
    have hmul : AddCircle.fourier (T := 2*Real.pi) (-1) x * AddCircle.fourier 1 x = 1 := by
      rw [← AddCircle.fourier_add]
      norm_num
    calc
      _ = (AddCircle.fourier (-1) x * AddCircle.fourier 1 x) * (AddCircle.fourier 1 x)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = _ := by rw [hmul, one_mul]
  rw [radialCircle, mul_inv, neg_neg, ← Complex.ofReal_inv, ← Real.exp_neg, ← hch]

/-- The Poisson-smoothed Fourier distribution has exactly the two
one-sided analytic right-limit functions as its radial jump. -/
theorem poisson_eq_right_jump (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (t : ℝ) (ht : 0 < t) (x : Angle) :
    poissonSeries b t x =
      rightF b (radialCircle t x) + rightP b (radialCircle (-t) x) := by
  let f := fun k : ℤ => ((Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k) * AddCircle.fourier k x
  have hs : Summable f := by
    apply ((poisson_weight_summable t ht).mul_right C).of_norm_bounded
    intro k
    change ‖((Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k) * AddCircle.fourier k x‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hn : ‖AddCircle.fourier k x‖ = 1 := Circle.norm_coe _
    rw [hn, mul_one]
    exact mul_le_mul_of_nonneg_left (hb k) (Real.exp_pos _).le
  have hnat : Summable (fun k : ℕ => f (k : ℤ)) := hs.comp_injective Nat.cast_injective
  have hneg : Summable (fun k : ℕ => f (-(k : ℤ))) := hs.comp_injective (neg_injective.comp Nat.cast_injective)
  change (∑' k : ℤ, f k) = _
  rw [hnat.tsum_of_nat_of_neg hneg]
  have he₁ (k : ℕ) : f (k : ℤ) = positiveCoeffs b k * (radialCircle t x)^k := by
    simp only [f, Int.natAbs_natCast, positiveCoeffs, radialCircle,
      RansfordFourier.fourier_pos_nat, mul_pow, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    rw [show -t * (k : ℝ) = (k : ℝ) * (-t) by ring]
    ring
  have he₂ (k : ℕ) : f (-(k : ℤ)) = b (-(k : ℤ)) * ((radialCircle (-t) x)⁻¹)^k := by
    rw [inverse_radialCircle_neg]
    simp only [f, Int.natAbs_neg, Int.natAbs_natCast, RansfordFourier.fourier_neg_nat, mul_pow,
      ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    rw [show -t * (k : ℝ) = (k : ℝ) * (-t) by ring]
    ring
  have h0 : f 0 = b 0 := by simp [f]
  simp_rw [he₁, he₂]
  rw [h0, rightF, rightP, powerSum, powerSum]
  have hn : Summable (fun k : ℕ => b (-(k : ℤ)) * ((radialCircle (-t) x)⁻¹)^k) :=
    hneg.congr he₂
  have hp : Summable (fun k : ℕ => negativeCoeffs b k * ((radialCircle (-t) x)⁻¹)^k) := by
    apply powerSum_summable _ C (negative_bound b C hb)
    rw [norm_inv, radialCircle_norm, neg_neg]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr ht)
  rw [hn.tsum_eq_zero_add, hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero, neg_zero, pow_zero, mul_one, negativeCoeffs, ite_true, zero_add]
  have he : (∑' k : ℕ, (if k+1 = 0 then 0 else b (-((k+1:ℕ):ℤ))) * (radialCircle (-t) x)⁻¹^(k+1)) =
      ∑' k : ℕ, b (-((k+1:ℕ):ℤ)) * (radialCircle (-t) x)⁻¹^(k+1) := by
      apply tsum_congr
      intro k
      simp
  rw [he]
  ring

theorem poisson_original_radial (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C)
    (t : ℝ) (ht : 0 < t) (x : Angle) :
    poissonSeries (extendCoeffs a) t x = Ransford.Shift.F a 0 (radialCircle t x) := by
  rw [poisson_eq_right_jump _ C (extend_bound a C ha) t ht x]
  have hF : rightF (extendCoeffs a) (radialCircle t x) = Ransford.Shift.F a 0 (radialCircle t x) := by
    unfold rightF powerSum positiveCoeffs extendCoeffs Ransford.Shift.F
    simp
  have hP : rightP (extendCoeffs a) (radialCircle (-t) x) = 0 := by
    unfold rightP powerSum negativeCoeffs extendCoeffs
    have he : (fun k : ℕ => (if k = 0 then 0 else if 0 ≤ -(k : ℤ) then a (-(k : ℤ)).toNat else 0) * (radialCircle (-t) x)⁻¹^k) = fun _ => (0 : ℂ) := by
      funext k
      by_cases hk : k = 0
      · simp [hk]
      · have _hkn : ¬ 0 ≤ -(k : ℤ) := by omega
        simp [hk]
    rw [he, tsum_zero]
  rw [hF,hP,add_zero]

end Ransford.Analytic

#print axioms Ransford.Analytic.radialCircle_ne
#print axioms Ransford.Analytic.radialCircle_norm
#print axioms Ransford.Analytic.radialCircle_coe
#print axioms Ransford.Analytic.inverse_radialCircle_neg
#print axioms Ransford.Analytic.poisson_eq_right_jump
#print axioms Ransford.Analytic.poisson_original_radial
