import RansfordTrace
import RansfordPrimitive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex-valued weak traces: graph Lipschitz estimates and L¹ pairings.
-/
open Set Filter MeasureTheory Complex Metric
open scoped Topology NNReal ContDiff
namespace Ransford.Trace

/-- A horizontal segment lying strictly above the graph has controlled
primitive increments. -/
theorem horizontal_increment (g : ℝ → ℝ) (Q H : ℂ → ℂ) (D : ℝ≥0)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D)
    (x y Y : ℝ) (hY : ∀ v ∈ uIcc x y, g v < Y) :
    ‖Q ((y : ℂ) + Complex.I * (Y : ℂ)) - Q ((x : ℂ) + Complex.I * (Y : ℂ))‖
      ≤ (D : ℝ) * |y-x| := by
  have hder (v : ℝ) (hv : v ∈ uIcc x y) :
      HasDerivAt (fun r : ℝ => Q ((r : ℂ) + Complex.I * (Y : ℂ)))
      (H ((v : ℂ) + Complex.I * (Y : ℂ))) v := by
    have hz : g (((v : ℂ) + Complex.I * (Y : ℂ))).re <
        (((v : ℂ) + Complex.I * (Y : ℂ))).im := by
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hY v hv
    have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 v := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := v))
    simpa [Function.comp_def] using! (hQ _ hz).complexToReal_fderiv.comp_hasDerivAt v
      (hr.add_const (Complex.I * (Y : ℂ)))
  rw [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := uIcc x y)
      (fun v hv => (hder v hv).differentiableAt) ?_
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  intro v hv
  rw [(hder v hv).deriv]
  apply hH
  simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hY v hv

/-- The pullback of a primitive to an offset graph is globally Lipschitz.
The constant D(1+3L) is sufficient; sharpness is not needed here. -/
theorem graph_primitive_lipschitz (g : ℝ → ℝ) (Q H : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D)
    (t : ℝ) (ht : 0 < t) :
    LipschitzWith (D * (1 + 3 * L)) (fun x => Q (graph g t x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let d := |y-x|
  let Y := g x + t + (L : ℝ) * d
  have hd : 0 ≤ d := abs_nonneg _
  have hY : ∀ v ∈ uIcc x y, g v < Y := by
    intro v hv
    have hgv := hg.dist_le_mul v x
    rw [Real.dist_eq, Real.dist_eq] at hgv
    have hdist : |v-x| ≤ d := abs_sub_left_of_mem_uIcc hv
    have hb := mul_le_mul_of_nonneg_left hdist L.coe_nonneg
    have hc := le_abs_self (g v-g x)
    dsimp [Y]
    linarith
  have hxY := hY x left_mem_uIcc
  have hyY := hY y right_mem_uIcc
  have hgxy := hg.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y] at hgxy
  have hxoff : t ≤ Y - g x := by dsimp [Y]; nlinarith [mul_nonneg L.coe_nonneg hd]
  have hyoff : t ≤ Y - g y := by
    have := neg_abs_le (g x - g y)
    dsimp [Y, d] at *
    linarith
  have h₁ := (vertical_increment g Q H D hQ hH x).dist_le_mul t ht (Y-g x)
      (show Y-g x ∈ Ioi 0 by simpa using sub_pos.mpr hxY)
  have h₂ := (vertical_increment g Q H D hQ hH y).dist_le_mul (Y-g y)
      (show Y-g y ∈ Ioi 0 by simpa using sub_pos.mpr hyY) t ht
  rw [Real.dist_eq, abs_of_nonpos (by linarith : t-(Y-g x) ≤ 0)] at h₁
  rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ Y-g y-t)] at h₂
  have hgraph (v : ℝ) : graph g (Y-g v) v = (v : ℂ) + Complex.I * (Y : ℂ) := by
    simp [graph]
  rw [hgraph] at h₁ h₂
  have hhor := horizontal_increment g Q H D hQ hH y x Y (by simpa [uIcc_comm] using hY)
  have hh : dist (Q ((x : ℂ) + Complex.I * (Y : ℂ))) (Q ((y : ℂ) + Complex.I * (Y : ℂ))) ≤ (D : ℝ)*d := by
    rw [dist_eq_norm]
    simpa [d, abs_sub_comm] using hhor
  have hstep₁ := dist_triangle (Q (graph g t x)) (Q ((x : ℂ) + Complex.I * (Y : ℂ))) (Q (graph g t y))
  have hstep₂ := dist_triangle (Q ((x : ℂ) + Complex.I * (Y : ℂ))) (Q ((y : ℂ) + Complex.I * (Y : ℂ))) (Q (graph g t y))
  have hgyx : g x - g y ≤ (L : ℝ) * d := (le_abs_self _).trans hgxy
  have htop : Y-g y-t ≤ 2 * (L : ℝ) * d := by dsimp [Y]; linarith
  have htopp := mul_le_mul_of_nonneg_left htop D.coe_nonneg
  rw [Real.dist_eq, abs_sub_comm x y]
  change _ ≤ (D : ℝ) * (1+3*(L : ℝ)) * d
  dsimp [Y] at h₁
  nlinarith

/-- Both real-coordinate projections preserve a Lipschitz constant. -/
theorem lip_re {q : ℝ → ℂ} {K : ℝ≥0} (hq : LipschitzWith K q) :
    LipschitzWith K (fun x => (q x).re) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hb := hq.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hb ⊢
  exact (by simpa [Real.norm_eq_abs, Complex.sub_re] using Complex.abs_re_le_norm (q x - q y) :
    ‖(q x).re - (q y).re‖ ≤ ‖q x - q y‖).trans hb

theorem lip_im {q : ℝ → ℂ} {K : ℝ≥0} (hq : LipschitzWith K q) :
    LipschitzWith K (fun x => (q x).im) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hb := hq.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hb ⊢
  exact (by simpa [Real.norm_eq_abs, Complex.sub_im] using Complex.abs_im_le_norm (q x - q y) :
    ‖(q x).im - (q y).im‖ ≤ ‖q x - q y‖).trans hb

theorem deriv_re_ae (q : ℝ → ℂ) (K : ℝ≥0) (hq : LipschitzWith K q) :
    ∀ᵐ x ∂volume, deriv (fun y => (q y).re) x = (deriv q x).re := by
  filter_upwards [hq.ae_differentiableAt_real] with x hx
  simpa [Function.comp_def] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv

theorem deriv_im_ae (q : ℝ → ℂ) (K : ℝ≥0) (hq : LipschitzWith K q) :
    ∀ᵐ x ∂volume, deriv (fun y => (q y).im) x = (deriv q x).im := by
  filter_upwards [hq.ae_differentiableAt_real] with x hx
  simpa [Function.comp_def] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv

/-- Exact decomposition of the complex derivative pairing into four real ones. -/
theorem complex_pair_re (q ψ : ℝ → ℂ) (K : ℝ≥0) (hq : LipschitzWith K q)
    (hψ : Integrable ψ) :
    (∫ x, ψ x * deriv q x).re =
      (∫ x, (ψ x).re * deriv (fun y => (q y).re) x) -
      (∫ x, (ψ x).im * deriv (fun y => (q y).im) x) := by
  have hD : ∀ᵐ x ∂volume, ‖deriv q x‖ ≤ (K : ℝ) :=
    Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hq)
  have hint := hψ.mul_bdd (measurable_deriv q).aestronglyMeasurable hD
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  simp only [Complex.reCLM_apply]
  have h₁ : Integrable (fun x => (ψ x).re * deriv (fun y => (q y).re) x) :=
    (Complex.reCLM.integrable_comp hψ).mul_bdd (measurable_deriv _).aestronglyMeasurable
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz (lip_re hq)))
  have h₂ : Integrable (fun x => (ψ x).im * deriv (fun y => (q y).im) x) :=
    (Complex.imCLM.integrable_comp hψ).mul_bdd (measurable_deriv _).aestronglyMeasurable
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz (lip_im hq)))
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards [deriv_re_ae q K hq, deriv_im_ae q K hq] with x hr hi
  simp [Complex.mul_re, hr, hi]

theorem complex_pair_im (q ψ : ℝ → ℂ) (K : ℝ≥0) (hq : LipschitzWith K q)
    (hψ : Integrable ψ) :
    (∫ x, ψ x * deriv q x).im =
      (∫ x, (ψ x).re * deriv (fun y => (q y).im) x) +
      (∫ x, (ψ x).im * deriv (fun y => (q y).re) x) := by
  have hD : ∀ᵐ x ∂volume, ‖deriv q x‖ ≤ (K : ℝ) :=
    Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hq)
  have hint := hψ.mul_bdd (measurable_deriv q).aestronglyMeasurable hD
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  simp only [Complex.imCLM_apply]
  have h₁ : Integrable (fun x => (ψ x).re * deriv (fun y => (q y).im) x) :=
    (Complex.reCLM.integrable_comp hψ).mul_bdd (measurable_deriv _).aestronglyMeasurable
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz (lip_im hq)))
  have h₂ : Integrable (fun x => (ψ x).im * deriv (fun y => (q y).re) x) :=
    (Complex.imCLM.integrable_comp hψ).mul_bdd (measurable_deriv _).aestronglyMeasurable
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz (lip_re hq)))
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [deriv_re_ae q K hq, deriv_im_ae q K hq] with x hr hi
  simp [Complex.mul_im, hr, hi]

/-- The real L¹ pairing theorem gives the complex result, for any filter. -/
theorem complex_derivative_pairing_L1 {ι : Type*} (F : Filter ι)
    (q : ι → ℝ → ℂ) (p ψ : ℝ → ℂ) (K : ℝ≥0)
    (hq : ∀ j, LipschitzWith K (q j)) (hp : LipschitzWith K p)
    (hψ : Integrable ψ)
    (hclose : ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in F,
      ∀ x ∈ uIcc a b, ‖q j x - p x‖ ≤ ε) :
    Tendsto (fun j => ∫ x, ψ x * deriv (q j) x) F
      (𝓝 (∫ x, ψ x * deriv p x)) := by
  have hcr (a b ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in F, ∀ x ∈ uIcc a b, |(q j x).re - (p x).re| ≤ ε := by
    filter_upwards [hclose a b ε he] with j hj x hx
    exact (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (q j x - p x) :
      |(q j x).re - (p x).re| ≤ ‖q j x - p x‖).trans (hj x hx)
  have hci (a b ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in F, ∀ x ∈ uIcc a b, |(q j x).im - (p x).im| ≤ ε := by
    filter_upwards [hclose a b ε he] with j hj x hx
    exact (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (q j x - p x) :
      |(q j x).im - (p x).im| ≤ ‖q j x - p x‖).trans (hj x hx)
  have hr : Integrable (fun x => (ψ x).re) := Complex.reCLM.integrable_comp hψ
  have hi : Integrable (fun x => (ψ x).im) := Complex.imCLM.integrable_comp hψ
  have hrr := derivative_pairing_L1 F (fun j x => (q j x).re) (fun x => (p x).re)
    (fun x => (ψ x).re) K (fun j => lip_re (hq j)) (lip_re hp) hr hcr
  have hii := derivative_pairing_L1 F (fun j x => (q j x).im) (fun x => (p x).im)
    (fun x => (ψ x).im) K (fun j => lip_im (hq j)) (lip_im hp) hi hci
  have hri := derivative_pairing_L1 F (fun j x => (q j x).im) (fun x => (p x).im)
    (fun x => (ψ x).re) K (fun j => lip_im (hq j)) (lip_im hp) hr hci
  have hir := derivative_pairing_L1 F (fun j x => (q j x).re) (fun x => (p x).re)
    (fun x => (ψ x).im) K (fun j => lip_re (hq j)) (lip_re hp) hi hcr
  have hre : Tendsto (fun j => (∫ x, ψ x * deriv (q j) x).re) F
      (𝓝 (∫ x, ψ x * deriv p x).re) := by
    simpa only [complex_pair_re (q _ ) ψ K (hq _) hψ, complex_pair_re p ψ K hp hψ] using hrr.sub hii
  have him : Tendsto (fun j => (∫ x, ψ x * deriv (q j) x).im) F
      (𝓝 (∫ x, ψ x * deriv p x).im) := by
    simpa only [complex_pair_im (q _ ) ψ K (hq _) hψ, complex_pair_im p ψ K hp hψ] using hri.add hir
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp him
  simpa [Function.comp_def, Complex.re_add_im] using h1.add (h2.mul_const Complex.I)

end Ransford.Trace

#print axioms Ransford.Trace.lip_re
#print axioms Ransford.Trace.lip_im
#print axioms Ransford.Trace.deriv_re_ae
#print axioms Ransford.Trace.deriv_im_ae
#print axioms Ransford.Trace.complex_pair_re
#print axioms Ransford.Trace.complex_pair_im
#print axioms Ransford.Trace.complex_derivative_pairing_L1

#print axioms Ransford.Trace.horizontal_increment
#print axioms Ransford.Trace.graph_primitive_lipschitz
