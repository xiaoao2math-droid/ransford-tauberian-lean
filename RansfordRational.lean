import RansfordWiener

open Set Filter Complex Metric MeasureTheory
open scoped Topology
namespace Ransford.Wiener
open Ransford.Support
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

noncomputable def testScale (c : ℂ) (φ : Test) : Test where
  f := fun x => c * φ x
  cont := φ.cont.const_mul c
  smooth := by simpa using! (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => c)).mul φ.smooth

@[simp] theorem testScale_apply (c : ℂ) (φ : Test) (x : Angle) : testScale c φ x = c * φ x := rfl

theorem coef_add (φ ψ : Test) (k : ℤ) :
    AddCircle.fourierCoeff (testAdd φ ψ) k = AddCircle.fourierCoeff φ k + AddCircle.fourierCoeff ψ k := by
  have hφ := φ.cont.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hψ := ψ.cont.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  exact congrFun (AddCircle.fourierCoeff_add hφ hψ) k

theorem coef_scale (c : ℂ) (φ : Test) (k : ℤ) :
    AddCircle.fourierCoeff (testScale c φ) k = c * AddCircle.fourierCoeff φ k :=
  AddCircle.fourierCoeff_const_mul φ c k

theorem normsum_add (φ ψ : Test) : normsum (testAdd φ ψ) ≤ normsum φ + normsum ψ := by
  unfold normsum
  rw [← (coef_summable φ).tsum_add (coef_summable ψ)]
  exact (coef_summable (testAdd φ ψ)).tsum_le_tsum (fun k => by rw [coef_add]; exact norm_add_le _ _) ((coef_summable φ).add (coef_summable ψ))

theorem normsum_scale (c : ℂ) (φ : Test) : normsum (testScale c φ) = ‖c‖ * normsum φ := by
  unfold normsum
  simp_rw [coef_scale, norm_mul]
  rw [tsum_mul_left]

theorem pairing_scale (b : ℤ → ℂ) (c : ℂ) (φ : Test) :
    pairing b (testScale c φ) = c * pairing b φ := by
  unfold pairing RansfordFourier.circlePair RansfordFourier.coeffPair
  simp_rw [coef_scale, mul_left_comm (b _) c]
  rw [tsum_mul_left]

theorem test_ext {φ ψ : Test} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext _ _ h

noncomputable def denom (z : ℂ) (u : Test) := testSub testOne (testScale z u)

theorem denom_apply (z : ℂ) (u : Test) (x : Angle) : denom z u x = 1 - z * u x := rfl

theorem denom_ne_zero (u : Test) (z : ℂ) (hz : ‖z‖ * normsum u < 1) (x : Angle) :
    denom z u x ≠ 0 := by
  intro h
  have he : z*u x = 1 := by have hh : 1-z*u x = 0 := h; exact (sub_eq_zero.mp hh).symm
  have hbound : ‖z*u x‖ ≤ ‖z‖*normsum u := by rw [norm_mul]; gcongr; exact normsum_pointwise u x
  rw [he, norm_one] at hbound
  linarith

noncomputable def rationalTest (ψ u : Test) (z : ℂ) (hz : ‖z‖ * normsum u < 1) : Test :=
  testDiv ψ (denom z u) (denom_ne_zero u z hz)

theorem rational_apply (ψ u : Test) (z : ℂ) (hz : ‖z‖*normsum u < 1) (x : Angle) :
    rationalTest ψ u z hz x = ψ x / (1-z*u x) := rfl

/-- A direct resolvent estimate: Q=ψ+z u Q, so the Wiener norm of
the rational test is uniformly controlled near zero. -/
theorem rational_norm_bound (ψ u : Test) (z : ℂ) (hz : ‖z‖ * normsum u < 1)
    (hh : ‖z‖ * normsum u ≤ 1/2) :
    normsum (rationalTest ψ u z hz) ≤ 2*normsum ψ := by
  let Q := rationalTest ψ u z hz
  have hQ : Q = testAdd ψ (testScale z (testMul u Q)) := by
    apply test_ext
    intro x
    have hne : 1-z*u x ≠ 0 := denom_ne_zero u z hz x
    change ψ x/(1-z*u x) = ψ x + z*(u x*(ψ x/(1-z*u x)))
    field_simp
    ring
  have h1 : normsum Q ≤ normsum ψ + ‖z‖ * normsum (testMul u Q) := by
    have h' := normsum_add ψ (testScale z (testMul u Q))
    rw [normsum_scale] at h'
    exact (congrArg (fun t : Test => normsum t) hQ).le.trans h'
  have h2 := normsum_mul u Q
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg z)
  have h4 := mul_le_mul_of_nonneg_right hh (normsum_nonneg Q)
  dsimp [Q] at *
  nlinarith

/-- The unbundled rational pairing is defined everywhere by the usual
division convention; locally, its denominator is bounded away from zero. -/
noncomputable def rationalPair (b : ℤ → ℂ) (ψ u : Test) (z : ℂ) : ℂ :=
  RansfordFourier.circlePair b (fun x => ψ x/(1-z*u x))

theorem rationalPair_eq (b : ℤ → ℂ) (ψ u : Test) (z : ℂ) (hz : ‖z‖*normsum u < 1) :
    rationalPair b ψ u z = pairing b (rationalTest ψ u z hz) := rfl

/-- Differentiability at zero from the exact algebraic second-order
remainder and the uniform Wiener norm estimate. -/
theorem rationalPair_deriv_zero (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (ψ u : Test) :
    HasDerivAt (rationalPair b ψ u) (pairing b (testMul ψ u)) 0 := by
  let P := testMul ψ (testMul u u)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have h0 : rationalPair b ψ u 0 = pairing b ψ := by
    unfold rationalPair pairing
    congr 1
    funext x
    simp
  have herr (z : ℂ) (hz : ‖z‖*normsum u < 1) :
      rationalPair b ψ u z - rationalPair b ψ u 0 - z * pairing b (testMul ψ u) =
        z^2 * pairing b (rationalTest P u z hz) := by
    have hident : rationalTest ψ u z hz =
        testAdd (testAdd ψ (testScale z (testMul ψ u)))
          (testScale (z^2) (rationalTest P u z hz)) := by
      apply test_ext
      intro x
      simp only [rational_apply, testAdd_apply, testMul_apply, testScale_apply, P]
      have hn : 1-z*u x ≠ 0 := denom_ne_zero u z hz x
      field_simp
      ring
    rw [rationalPair_eq b ψ u z hz, hident, pairing_add b C hb, pairing_add b C hb, pairing_scale, pairing_scale, h0]
    ring
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero, smul_eq_mul]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := min (1/(2*(normsum u+1))) (ε/(2*C*normsum P+1))
  have hδ : 0 < δ := by dsimp [δ]; have := normsum_nonneg u; have := normsum_nonneg P; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
  have hzn : ‖z‖ < δ := by simpa using hz
  have hsmall : ‖z‖*normsum u ≤ 1/2 := by
    have hz' : ‖z‖ < 1/(2*(normsum u+1)) := hzn.trans_le (min_le_left _ _)
    have := (lt_div_iff₀ (by linarith [normsum_nonneg u] : 0 < 2*(normsum u+1))).mp hz'
    nlinarith [norm_nonneg z]
  have hzgood : ‖z‖*normsum u < 1 := hsmall.trans_lt (by norm_num)
  rw [herr z hzgood, norm_mul, norm_pow]
  have hbnd := pairing_normsum b C hb (rationalTest P u z hzgood)
  have hbnd' := mul_le_mul_of_nonneg_left (rational_norm_bound P u z hzgood hsmall) hC
  have hεz : ‖z‖ * (2*C*normsum P) ≤ ε := by
    have hz' : ‖z‖ < ε/(2*C*normsum P+1) := hzn.trans_le (min_le_right _ _)
    have hp := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hC) (normsum_nonneg P)
    have := (lt_div_iff₀ (by linarith : 0 < 2*C*normsum P+1)).mp hz'
    nlinarith [norm_nonneg z]
  have h := mul_le_mul_of_nonneg_left (hbnd.trans hbnd') (sq_nonneg ‖z‖)
  calc
    _ ≤ ‖z‖^2 * (C*(2*normsum P)) := h
    _ = ‖z‖ * (‖z‖ * (2*C*normsum P)) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hεz (norm_nonneg z)]

/-- Holomorphicity at any parameter with a globally nonzero denominator.
The expansion uses new fixed tests centered at this parameter. -/
theorem rationalPair_deriv_at (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (ψ u : Test) (p : ℂ) (hp : ∀ x, 1-p*u x ≠ 0) :
    DifferentiableAt ℂ (rationalPair b ψ u) p := by
  let ψp := testDiv ψ (denom p u) hp
  let up := testDiv u (denom p u) hp
  have h0 := rationalPair_deriv_zero b C hb ψp up
  have hs : HasDerivAt (fun z : ℂ => z-p) 1 p := (hasDerivAt_id p).sub_const p
  have h0' : HasDerivAt (rationalPair b ψp up) (pairing b (testMul ψp up)) ((fun z : ℂ => z-p) p) := by simpa using h0
  have h := h0'.comp (h := fun z : ℂ => z-p) p hs
  have he : (fun z => rationalPair b ψp up (z-p)) =ᶠ[𝓝 p] rationalPair b ψ u := by
    have ht : Tendsto (fun z : ℂ => ‖z-p‖*normsum up) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => ‖z-p‖*normsum up) := by fun_prop
      simpa using hc.continuousAt (x := p) |>.tendsto
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
    unfold rationalPair
    congr 1
    funext x
    change (ψ x / (1-p*u x))/(1-(z-p)*(u x/(1-p*u x))) = ψ x/(1-z*u x)
    have hne := hp x
    have hne' : 1-(z-p)*(u x/(1-p*u x)) ≠ 0 :=
      denom_ne_zero up (z-p) hz x
    have hz' : 1-z*u x ≠ 0 := by
      intro hz'
      apply hne'
      field_simp [hne]
      linear_combination hz'
    field_simp [hne,hne',hz']
    ring
  have hd : HasDerivAt (fun z => rationalPair b ψp up (z-p)) (pairing b (testMul ψp up)) p := by
    simpa [Function.comp_def] using h
  exact (hd.congr_of_eventuallyEq he.symm).differentiableAt

theorem rationalPair_holomorphic (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (ψ u : Test) :
    DifferentiableOn ℂ (rationalPair b ψ u) {z : ℂ | ‖z‖*normsum u < 1} := by
  intro z hz
  exact (rationalPair_deriv_at b C hb ψ u z (denom_ne_zero u z hz)).differentiableWithinAt

end Ransford.Wiener
#print axioms Ransford.Wiener.coef_add
#print axioms Ransford.Wiener.coef_scale
#print axioms Ransford.Wiener.normsum_add
#print axioms Ransford.Wiener.normsum_scale
#print axioms Ransford.Wiener.pairing_scale
#print axioms Ransford.Wiener.denom_ne_zero
#print axioms Ransford.Wiener.rational_norm_bound
#print axioms Ransford.Wiener.rationalPair_deriv_zero

#print axioms Ransford.Wiener.rationalPair_deriv_at
#print axioms Ransford.Wiener.rationalPair_holomorphic
