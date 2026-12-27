import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# Components of the weak trace argument (Lemma 2.3)
The chain rule on a Lipschitz graph and the distributional convergence of
derivatives of uniformly converging Lipschitz real primitives.
These do not yet constitute a construction of the full weak trace.
-/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal ContDiff
namespace Ransford.Trace

def graph (g : ℝ → ℝ) (t x : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * ((g x + t : ℝ) : ℂ)

/-- Derivative of the graph parametrization at differentiability points. -/
theorem graph_hasDerivAt (g : ℝ → ℝ) (t x : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (graph g t) (1 + Complex.I * ((deriv g x : ℝ) : ℂ)) x := by
  have h₁ : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := x))
  have h₂ := (hg.hasDerivAt.add_const t).ofReal_comp
  convert h₁.add (h₂.const_mul Complex.I) using 1
  funext y
  simp [graph, Pi.add_apply, Complex.ofReal_add]

/-- The primitive chain rule appearing in the proof of Lemma 2.3 holds
almost everywhere for each positive graph offset. -/
theorem graph_chain_ae (g : ℝ → ℝ) (Q H : ℂ → ℂ)
    (L : ℝ≥0) (hg : LipschitzWith L g) (t : ℝ) (ht : 0 < t)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z) :
    ∀ᵐ x ∂volume, HasDerivAt (fun y : ℝ => Q (graph g t y))
      (H (graph g t x) * (1 + Complex.I * ((deriv g x : ℝ) : ℂ))) x := by
  filter_upwards [hg.ae_differentiableAt_real] with x hx
  have hz : g (graph g t x).re < (graph g t x).im := by
    simp [graph, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    linarith
  have h := (hQ _ hz).complexToReal_fderiv.comp_hasDerivAt x
    (graph_hasDerivAt g t x hx)
  simpa [Function.comp_def, mul_comm] using! h

/-- The graph derivative factor can be divided out without amplification. -/
theorem graph_factor_norm (v : ℝ) : 1 ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ := by
  have h := Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (v : ℂ))
  simpa [Complex.add_re, Complex.mul_re] using h

/-- The a.e. graph derivative has the bound used for integration by parts. -/
theorem graph_deriv_bound_ae (g : ℝ → ℝ) (Q H : ℂ → ℂ)
    (L D : ℝ≥0) (hg : LipschitzWith L g) (t : ℝ) (ht : 0 < t)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D) :
    ∀ᵐ x ∂volume, ‖deriv (fun y : ℝ => Q (graph g t y)) x‖
      ≤ (D : ℝ) * (1 + L) := by
  filter_upwards [graph_chain_ae g Q H L hg t ht hQ] with x hx
  rw [hx.deriv, norm_mul]
  have hz : g (graph g t x).re < (graph g t x).im := by
    simp [graph, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    linarith
  apply mul_le_mul (hH _ hz) ?_ (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((deriv g x : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = 1 + ‖deriv g x‖ := by simp
    _ ≤ 1 + (L : ℝ) := by
      gcongr
      exact norm_deriv_le_of_lipschitz hg

/-- A uniformly bounded primitive derivative controls its vertical increments. -/
theorem vertical_increment (g : ℝ → ℝ) (Q H : ℂ → ℂ) (D : ℝ≥0)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D) (x : ℝ) :
    LipschitzOnWith D (fun t : ℝ => Q (graph g t x)) (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun v : ℝ => Q (graph g v x))
        (H (graph g t x) * Complex.I) t := by
    have hz : g (graph g t x).re < (graph g t x).im := by
      simp [graph, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      exact ht
    have hr : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x := t))
    have hg' : HasDerivAt (fun v : ℝ => graph g v x) Complex.I t := by
      simpa [graph] using ((hr.const_add (g x : ℂ)).const_mul Complex.I).const_add (x : ℂ)
    simpa [Function.comp_def] using! (hQ _ hz).complexToReal_fderiv.comp_hasDerivAt t hg'
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
  rw [dist_eq_norm, dist_eq_norm]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (s := Ioi (0 : ℝ)) (fun v hv => (hd v hv).differentiableAt) ?_
      (convex_Ioi _) hu ht
  intro v hv
  rw [(hd v hv).deriv, norm_mul, Complex.norm_I, mul_one]
  apply hH
  simp [graph, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  exact hv

/-- The boundary primitive exists with the sharp uniform-in-x error bound
once its vertical increments satisfy the estimate above. -/
theorem vertical_limit (q : ℝ → ℂ) (D : ℝ≥0)
    (hq : LipschitzOnWith D q (Ioi 0)) :
    ∃ p : ℂ, Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) ∧
      ∀ t > 0, ‖q t - p‖ ≤ (D : ℝ) * t := by
  have hc : Cauchy (𝓝[>] (0 : ℝ)) :=
    cauchy_nhds.mono nhdsWithin_le_nhds
  have hmap := hc.map_of_le hq.uniformContinuousOn (by exact inf_le_right)
  obtain ⟨p, hp⟩ := cauchy_map_iff_exists_tendsto.mp hmap
  refine ⟨p, hp, ?_⟩
  intro t ht
  have hleft : Tendsto (fun v => ‖q t - q v‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖q t - p‖) :=
    (tendsto_const_nhds.sub hp).norm
  have hright : Tendsto (fun v : ℝ => (D : ℝ) * ‖t - v‖) (𝓝[>] (0 : ℝ)) (𝓝 ((D : ℝ) * t)) := by
    simpa [Real.norm_of_nonneg ht.le] using
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm :
        Tendsto (fun v : ℝ => ‖t - v‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖t - 0‖))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv
  simpa [dist_eq_norm] using hq.dist_le_mul t ht v hv

/-- Uniform approximation of the graph boundary primitive. -/
theorem graph_primitive_boundary (g : ℝ → ℝ) (Q H : ℂ → ℂ) (D : ℝ≥0)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D) :
    ∃ q : ℝ → ℂ, (∀ x, Tendsto (fun t : ℝ => Q (graph g t x))
      (𝓝[>] (0 : ℝ)) (𝓝 (q x))) ∧
      ∀ x t, 0 < t → ‖Q (graph g t x) - q x‖ ≤ (D : ℝ) * t := by
  choose q hq using fun x => vertical_limit (fun t => Q (graph g t x)) D
    (vertical_increment g Q H D hQ hH x)
  exact ⟨q, fun x => (hq x).1, fun x t ht => (hq x).2 t ht⟩

/-- Passing to a boundary limit preserves any common Lipschitz bound.
This is the quantitative limit step in the weak trace proof. -/
theorem boundary_lipschitz (q : ℝ → ℂ) (qₜ : ℝ → ℝ → ℂ) (K : ℝ≥0)
    (hlim : ∀ x, Tendsto (fun t => qₜ t x) (𝓝[>] (0 : ℝ)) (𝓝 (q x)))
    (hlip : ∀ t > 0, LipschitzWith K (qₜ t)) : LipschitzWith K q := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  apply le_of_tendsto ((hlim x).dist (hlim y))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact (hlip t ht).dist_le_mul x y

/-- The uniform boundary approximation transfers convergence on each
positive offset to uniform convergence of the boundary primitives. -/
theorem boundary_stability (q : ℕ → ℝ → ℂ) (p : ℝ → ℂ)
    (qₜ : ℕ → ℝ → ℝ → ℂ) (pₜ : ℝ → ℝ → ℂ)
    (D : ℝ≥0) (S : Set ℝ)
    (hq : ∀ j x t, 0 < t → ‖qₜ j t x - q j x‖ ≤ (D : ℝ) * t)
    (hp : ∀ x t, 0 < t → ‖pₜ t x - p x‖ ≤ (D : ℝ) * t)
    (hconv : ∀ t > 0, ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ x ∈ S, ‖qₜ j t x - pₜ t x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ S, ‖q j x - p x‖ ≤ ε := by
  intro ε hε
  let t := ε / (4 * ((D : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htD : (D : ℝ) * t ≤ ε / 4 := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * ((D : ℝ) + 1))]
    nlinarith
  filter_upwards [hconv t ht (ε/2) (by positivity)] with j hj x hx
  have h₁ := hq j x t ht
  have h₂ := hp x t ht
  have h₃ := hj x hx
  have hr := dist_triangle (q j x) (pₜ t x) (p x)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hr
  have hr' := dist_triangle (q j x) (qₜ j t x) (pₜ t x)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hr'
  rw [norm_sub_rev (q j x) (qₜ j t x)] at hr'
  linarith

/-- Uniformly close Lipschitz primitives give close derivative pairings.
The real-valued form applies separately to real and imaginary parts. -/
theorem derivative_pairing_estimate (q p φ : ℝ → ℝ) (Kq Kp Kφ : ℝ≥0)
    (hq : LipschitzWith Kq q) (hp : LipschitzWith Kp p)
    (hφ : LipschitzWith Kφ φ) (a b ε : ℝ) (_hε : 0 ≤ ε)
    (ha : φ a = 0) (hb : φ b = 0)
    (hclose : ∀ x ∈ uIcc a b, |q x - p x| ≤ ε) :
    ‖(∫ x in a..b, φ x * deriv q x) - (∫ x in a..b, φ x * deriv p x)‖
      ≤ (Kφ : ℝ) * ε * |b - a| := by
  have hqac := hq.lipschitzOnWith (s := uIcc a b) |>.absolutelyContinuousOnInterval
  have hpac := hp.lipschitzOnWith (s := uIcc a b) |>.absolutelyContinuousOnInterval
  have hφac := hφ.lipschitzOnWith (s := uIcc a b) |>.absolutelyContinuousOnInterval
  rw [hφac.integral_mul_deriv_eq_deriv_mul hqac,
      hφac.integral_mul_deriv_eq_deriv_mul hpac]
  simp only [ha, hb, zero_mul, sub_self, zero_sub, neg_sub_neg]
  have hpi := hφac.intervalIntegrable_deriv.mul_continuousOn hpac.continuousOn
  have hqi := hφac.intervalIntegrable_deriv.mul_continuousOn hqac.continuousOn
  rw [← intervalIntegral.integral_sub hpi hqi]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [← mul_sub, norm_mul]
  have hbφ := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hφ
  have hbqp : ‖p x - q x‖ ≤ ε := by
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact hclose x (uIoc_subset_uIcc hx)
  exact mul_le_mul hbφ hbqp (norm_nonneg _) (by positivity)

/-- Distributional convergence of derivatives on bounded real intervals. -/
theorem derivative_pairing_tendsto {ι : Type*} (F : Filter ι) (q : ι → ℝ → ℝ) (p φ : ℝ → ℝ)
    (Kq Kp Kφ : ℝ≥0) (hq : ∀ j, LipschitzWith Kq (q j))
    (hp : LipschitzWith Kp p) (hφ : LipschitzWith Kφ φ)
    (a b : ℝ) (ha : φ a = 0) (hb : φ b = 0)
    (hclose : ∀ ε > 0, ∀ᶠ j in F, ∀ x ∈ uIcc a b, |q j x - p x| ≤ ε) :
    Tendsto (fun j => ∫ x in a..b, φ x * deriv (q j) x) F
       (𝓝 (∫ x in a..b, φ x * deriv p x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D : ℝ := (Kφ : ℝ) * |b - a|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hδ : 0 < ε / (D + 1) := div_pos hε (by linarith)
  filter_upwards [hclose _ hδ] with j hj
  rw [dist_eq_norm]
  have h := derivative_pairing_estimate (q j) p φ Kq Kp Kφ (hq j) hp hφ
    a b (ε / (D + 1)) hδ.le ha hb hj
  calc
    _ ≤ (Kφ : ℝ) * (ε / (D + 1)) * |b - a| := h
    _ = D * (ε / (D + 1)) := by unfold D; ring
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < D + 1)]
      nlinarith
/-- A compactly supported smooth test is handled by interval integration by parts. -/
theorem derivative_pairing_smooth {ι : Type*} (F : Filter ι) (q : ι → ℝ → ℝ) (p φ : ℝ → ℝ)
    (K : ℝ≥0) (hq : ∀ j, LipschitzWith K (q j)) (hp : LipschitzWith K p)
    (hφ : HasCompactSupport φ) (hφs : ContDiff ℝ ∞ φ)
    (hclose : ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in F,
      ∀ x ∈ uIcc a b, |q j x - p x| ≤ ε) :
    Tendsto (fun j => ∫ x, φ x * deriv (q j) x) F
      (𝓝 (∫ x, φ x * deriv p x)) := by
  obtain ⟨l, hl⟩ := hφ.bddBelow
  obtain ⟨u, hu⟩ := hφ.bddAbove
  let a := l - 1
  let b := u + 1
  have hsupport : Function.support φ ⊆ Ioo a b := by
    intro x hx
    have hxl := hl (subset_tsupport φ hx)
    have hxu := hu (subset_tsupport φ hx)
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have ha : φ a = 0 := by
    by_contra h
    have := (hsupport h).1
    exact (lt_irrefl a) this
  have hb : φ b = 0 := by
    by_contra h
    have := (hsupport h).2
    exact (lt_irrefl b) this
  obtain ⟨Kφ, hKφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ hφs (by simp)
  have hi (v : ℝ → ℝ) :
      (∫ x in a..b, φ x * deriv v x) = ∫ x, φ x * deriv v x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hxφ : x ∈ Function.support φ := by
      change φ x ≠ 0
      intro h
      exact hx (by simp [h])
    exact ⟨(hsupport hxφ).1, (hsupport hxφ).2.le⟩
  simpa only [hi] using derivative_pairing_tendsto F q p φ K K Kφ hq hp hKφ
    a b ha hb (hclose a b)

/-- L¹ approximation controls the error in a derivative pairing. -/
theorem derivative_pairing_L1_error (q ψ φ : ℝ → ℝ) (K : ℝ≥0)
    (hq : LipschitzWith K q) (hψ : Integrable ψ) (hφ : Integrable φ) :
    ‖(∫ x, ψ x * deriv q x) - (∫ x, φ x * deriv q x)‖
      ≤ (K : ℝ) * ∫ x, ‖ψ x - φ x‖ := by
  have hD : ∀ᵐ x ∂volume, ‖deriv q x‖ ≤ (K : ℝ) :=
    Eventually.of_forall (fun x => norm_deriv_le_of_lipschitz hq)
  have hm : AEStronglyMeasurable (deriv q) volume := (measurable_deriv q).aestronglyMeasurable
  rw [← integral_sub (hψ.mul_bdd hm hD) (hφ.mul_bdd hm hD)]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.norm_integral_le_of_norm_le ((hψ.sub hφ).norm.const_mul (K : ℝ))
  filter_upwards [hD] with x hx
  rw [← sub_mul, norm_mul, mul_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- For real Lipschitz primitives, the distributional derivative convergence
extends from smooth tests to every integrable real test. -/
theorem derivative_pairing_L1 {ι : Type*} (F : Filter ι) (q : ι → ℝ → ℝ) (p ψ : ℝ → ℝ)
    (K : ℝ≥0) (hq : ∀ j, LipschitzWith K (q j)) (hp : LipschitzWith K p)
    (hψ : Integrable ψ)
    (hclose : ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in F,
      ∀ x ∈ uIcc a b, |q j x - p x| ≤ ε) :
    Tendsto (fun j => ∫ x, ψ x * deriv (q j) x) F
      (𝓝 (∫ x, ψ x * deriv p x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨φ, hφc, hφs, happrox⟩ := (memLp_one_iff_integrable.mpr hψ).exist_eLpNorm_sub_le
    ENNReal.one_ne_top (by norm_num) hδ
  have hφ : Integrable φ := hφs.continuous.integrable_of_hasCompactSupport hφc
  have hnorm : (∫ x, ‖ψ x - φ x‖) ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hψ.sub hφ).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hψ.sub hφ)] at happrox
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 happrox
  have hKδ : (K : ℝ) * δ ≤ ε / 4 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))]
    nlinarith
  have hconv := Metric.tendsto_nhds.mp
    (derivative_pairing_smooth F q p φ K hq hp hφc hφs hclose) (ε/2) (by positivity)
  filter_upwards [hconv] with j hj
  rw [dist_eq_norm] at hj ⊢
  have hj₁ := derivative_pairing_L1_error (q j) ψ φ K (hq j) hψ hφ
  have hp₁ := derivative_pairing_L1_error p ψ φ K hp hψ hφ
  have hbound := mul_le_mul_of_nonneg_left hnorm K.coe_nonneg
  let A := ∫ x, ψ x * deriv (q j) x
  let B := ∫ x, φ x * deriv (q j) x
  let C := ∫ x, φ x * deriv p x
  let D := ∫ x, ψ x * deriv p x
  change ‖A - D‖ < ε
  change ‖A - B‖ ≤ _ at hj₁
  change ‖D - C‖ ≤ _ at hp₁
  change ‖B - C‖ < _ at hj
  have h₁ := dist_triangle A B D
  have h₂ := dist_triangle B C D
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev C D] at h₂
  linarith

end Ransford.Trace

#print axioms Ransford.Trace.graph_hasDerivAt
#print axioms Ransford.Trace.graph_chain_ae
#print axioms Ransford.Trace.graph_factor_norm
#print axioms Ransford.Trace.derivative_pairing_estimate
#print axioms Ransford.Trace.derivative_pairing_tendsto

#print axioms Ransford.Trace.vertical_increment
#print axioms Ransford.Trace.vertical_limit

#print axioms Ransford.Trace.graph_primitive_boundary
#print axioms Ransford.Trace.boundary_lipschitz

#print axioms Ransford.Trace.boundary_stability

#print axioms Ransford.Trace.graph_deriv_bound_ae

#print axioms Ransford.Trace.derivative_pairing_smooth
#print axioms Ransford.Trace.derivative_pairing_L1_error
#print axioms Ransford.Trace.derivative_pairing_L1
