import RansfordCauchyCutoff
import RansfordSupportElimination

open Set Filter Metric Complex Topology MeasureTheory
open scoped Topology
noncomputable section
namespace Ransford.Analytic
open Ransford.Support Ransford.Wiener Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem kernel_pair_inside (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) :
    pairing b (kernelTest z hz.ne) = rightF b z := by
  change RansfordFourier.circlePair b (fun x : Angle => kernelTest z hz.ne x) = _
  simp_rw [kernelTest_apply]
  exact RansfordFourier.insideCauchy_pair b C hb z hz

theorem kernel_pair_outside (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (z : ℂ) (hz : 1 < ‖z‖) :
    pairing b (kernelTest z hz.ne') = -rightP b z := by
  change RansfordFourier.circlePair b (fun x : Angle => kernelTest z hz.ne' x) = _
  simp_rw [kernelTest_apply]
  change RansfordFourier.circlePair b (fun x : Angle => (1-z*AddCircle.fourier (-1) x)⁻¹) = _
  rw [RansfordFourier.outsideCauchy_pair b C hb z hz]
  unfold rightP powerSum
  congr 1
  have hp : Summable (fun k => negativeCoeffs b k * z⁻¹^k) :=
    powerSum_summable _ C (negative_bound b C hb) z⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  rw [hp.tsum_eq_zero_add]
  simp only [negativeCoeffs, ite_true, zero_mul, zero_add]
  apply tsum_congr
  intro k
  simp

theorem angleExp_real_char (w : ℂ) (hw : w.im = 0) :
    angleExp w = unitChar (w.re : Angle) := by
  have he : (w.re : ℂ) = w := by
    apply Complex.ext
    · simp
    · simpa using hw.symm
  have hr := radialCircle_coe 0 w.re
  simp only [radialCircle, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, radial, Complex.ofReal_zero, sub_zero] at hr
  rw [unitChar, testMonomial]
  change angleExp w = AddCircle.fourier 1 (w.re : Angle)
  rw [hr, angleExp, he]

/-- The unique extension on the real line is defined using radial
limits from the upper half-plane. Off the line the definitions
are exactly the two analytic right-limit functions. -/
def glued (b : ℤ → ℂ) (w : ℂ) : ℂ :=
  if 0 < w.im then rightF b (angleExp w)
  else if w.im < 0 then -rightP b (angleExp w)
  else limUnder (𝓝[>] (0 : ℝ)) (fun t => rightF b (angleExp (w + Complex.I*(t : ℂ))))

theorem glued_up (b : ℤ → ℂ) (w : ℂ) (hw : 0 < w.im) : glued b w = rightF b (angleExp w) := by simp [glued,hw]
theorem glued_down (b : ℤ → ℂ) (w : ℂ) (hw : w.im < 0) : glued b w = -rightP b (angleExp w) := by simp [glued, hw, not_lt.mpr hw.le]

/-- Unconditional gluing of the inner and outer Cauchy transforms
on the complement of the genuine lifted support. -/
theorem glued_holomorphic (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (glued b) {w : ℂ | w.im ≠ 0 ∨ (w.re : Angle) ∉ support b} := by
  intro w hw
  rcases lt_trichotomy w.im 0 with hn | he | hp
  · have h := (rightP_halfplane_hol b C hb w hn).differentiableAt
      ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn)
    apply h.neg.congr_of_eventuallyEq ?_ |>.differentiableWithinAt
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn] with z hz
    exact glued_down b z hz
  · have hsupport : (w.re : Angle) ∉ support b := hw.resolve_left (not_not_intro he)
    obtain ⟨r,hr,Q,hQ,hmatch⟩ := local_cauchy_continuation b C hb (w.re : Angle) hsupport
    let D : Set ℂ := angleExp ⁻¹' ball (unitChar (w.re : Angle)) r
    have hDopen : IsOpen D := isOpen_ball.preimage angleExp_differentiable.continuous
    have hwD : w ∈ D := by
      change angleExp w ∈ ball _ r
      rw [angleExp_real_char w he]
      exact mem_ball_self hr
    have hQD : DifferentiableOn ℂ (fun z => Q (angleExp z)) D :=
      hQ.comp angleExp_differentiable.differentiableOn (fun z hz => hz)
    have hmatchD (z : ℂ) (hz : z ∈ D) (hnz : z.im ≠ 0) : glued b z = Q (angleExp z) := by
      rcases lt_or_gt_of_ne hnz with hn | hp
      · have hnorm : 1 < ‖angleExp z‖ := lower_exp_maps hn
        rw [hmatch _ hz hnorm.ne', kernel_pair_outside b C hb _ hnorm, glued_down b z hn]
      · have hnorm : ‖angleExp z‖ < 1 := by
          rw [angleExp_norm, Real.exp_lt_one_iff]
          exact neg_lt_zero.mpr hp
        rw [hmatch _ hz hnorm.ne, kernel_pair_inside b C hb _ hnorm, glued_up b z hp]
    have hEqD (z : ℂ) (hz : z ∈ D) : glued b z = Q (angleExp z) := by
      by_cases hnz : z.im ≠ 0
      · exact hmatchD z hz hnz
      have hzreal : z.im = 0 := not_ne_iff.mp hnz
      have hlim : Tendsto (fun t : ℝ => z + Complex.I*(t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        have hc : Continuous (fun t : ℝ => z + Complex.I*(t : ℂ)) := by fun_prop
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
      have hQlim : Tendsto (fun t : ℝ => Q (angleExp (z + Complex.I*(t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 (Q (angleExp z))) :=
        ((hQD.continuousOn.continuousAt (hDopen.mem_nhds hz)).tendsto).comp hlim
      have hFlim : Tendsto (fun t : ℝ => rightF b (angleExp (z + Complex.I*(t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 (Q (angleExp z))) := by
        apply hQlim.congr'
        filter_upwards [hlim.eventually (hDopen.mem_nhds hz), self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htD ht
        have him : (z+Complex.I*(t : ℂ)).im = t := by simp [Complex.add_im,Complex.mul_im,hzreal]
        have hp' : 0 < (z+Complex.I*(t : ℂ)).im := him.symm ▸ ht
        exact ((glued_up b _ hp').symm.trans (hmatchD _ htD hp'.ne')).symm
      simp only [glued, hzreal, lt_self_iff_false, ite_false]
      exact hFlim.limUnder_eq
    have hdiff := (hQD w hwD).differentiableAt (hDopen.mem_nhds hwD)
    apply (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hDopen.mem_nhds hwD] with z hz
    exact hEqD z hz
  · have h := (rightF_halfplane_hol b C hb w hp).differentiableAt
      ((isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ))) Complex.continuous_im).mem_nhds hp)
    apply (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ))) Complex.continuous_im).mem_nhds hp] with z hz
    exact glued_up b z hz

/-- Coefficient decay for bounded coefficients; no gluing hypothesis
remains. Only extension at each boundary point where the partial sums
are unbounded is required. -/
theorem coefficient_decay_bounded (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C)
    (hregular : ∀ x : ℝ,
      (¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M) →
      ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ (x : Angle) ∈ W ∧ ContinuousOn H W ∧
        (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    Tendsto a atTop (𝓝 0) := by
  apply coefficient_decay_of_rightLimit_gluing a C ha hregular
  intro b ns hns hb hlim
  exact ⟨glued b, glued_holomorphic b C hb, glued_up b, glued_down b⟩

/-- Coefficient decay when there is a single point with bounded
partial sums (in particular a nonempty singular set), and a local
extension at every other point where the partial sums are unbounded. -/
theorem coefficient_decay_of_one_bounded_point (a : ℕ → ℂ)
    (hpoint : ∃ x M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M)
    (hregular : ∀ x : ℝ,
      (¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M) →
      ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ (x : Angle) ∈ W ∧ ContinuousOn H W ∧
        (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨x,M,hx⟩ := hpoint
  have hb := Ransford.coefficient_bound a _ (Complex.norm_exp_I_mul_ofReal x) M hx
  exact coefficient_decay_bounded a (2*M) hb hregular

end Ransford.Analytic
#print axioms Ransford.Analytic.kernel_pair_inside
#print axioms Ransford.Analytic.kernel_pair_outside
#print axioms Ransford.Analytic.angleExp_real_char
#print axioms Ransford.Analytic.glued_up
#print axioms Ransford.Analytic.glued_down
#print axioms Ransford.Analytic.glued_holomorphic
#print axioms Ransford.Analytic.coefficient_decay_bounded

#print axioms Ransford.Analytic.coefficient_decay_of_one_bounded_point
