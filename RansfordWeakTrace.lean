import Mathlib.Analysis.Complex.Convex
import RansfordComplexTrace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Weak L¹ traces on Lipschitz graphs
This specializes the existence statement to the upper half-plane functions
used by the manuscript, without assuming a general primitive theorem.
-/
open Set Filter MeasureTheory Complex Metric
open scoped Topology NNReal
namespace Ransford.Trace

noncomputable def factor (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  1 + Complex.I * ((deriv g x : ℝ) : ℂ)

theorem factor_ne_zero (g : ℝ → ℝ) (x : ℝ) : factor g x ≠ 0 := by
  intro h
  have hb := graph_factor_norm (deriv g x)
  unfold factor at h
  rw [h, norm_zero] at hb
  norm_num at hb

theorem measurable_factor (g : ℝ → ℝ) : Measurable (factor g) := by
  unfold factor
  fun_prop

theorem factor_inv_bound (g : ℝ → ℝ) (x : ℝ) : ‖(factor g x)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (graph_factor_norm (deriv g x))

theorem integrable_div_factor (g : ℝ → ℝ) (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    Integrable (fun x => ψ x / factor g x) := by
  simp only [div_eq_mul_inv]
  exact hψ.mul_bdd (measurable_factor g).inv.aestronglyMeasurable
    (Eventually.of_forall (factor_inv_bound g))

/-- The upper-graph boundary primitive and its trace. This estimate uses
a convenient global Lipschitz constant; the optimal essential bound
is a separate consequence of the weak convergence. -/
theorem graph_trace_of_primitive (g : ℝ → ℝ) (Q H : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g)
    (hQ : ∀ z : ℂ, g z.re < z.im → HasDerivAt Q (H z) z)
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D) :
    ∃ q : ℝ → ℂ, LipschitzWith (D * (1 + 3 * L)) q ∧
      (∀ x t, 0 < t → ‖Q (graph g t x) - q x‖ ≤ (D : ℝ)*t) ∧
      (∀ ψ : ℝ → ℂ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * (deriv q x / factor g x)))) := by
  obtain ⟨q, hlim, happrox⟩ := graph_primitive_boundary g Q H D hQ hH
  let K := D * (1 + 3*L)
  have hqt (t : ℝ) (ht : 0 < t) : LipschitzWith K (fun x => Q (graph g t x)) :=
    graph_primitive_lipschitz g Q H L D hg hQ hH t ht
  have hq : LipschitzWith K q := boundary_lipschitz q (fun t x => Q (graph g t x)) K hlim hqt
  refine ⟨q, hq, happrox, ?_⟩
  intro ψ hψ
  let qt : ℝ → ℝ → ℂ := fun t => if 0 < t then (fun x => Q (graph g t x)) else q
  have hqt' (t : ℝ) : LipschitzWith K (qt t) := by
    by_cases ht : 0 < t
    · simpa [qt, ht] using hqt t ht
    · simpa [qt, ht] using hq
  have hclose (a b ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ uIcc a b, ‖qt t x - q x‖ ≤ ε := by
    have hδ : 0 < ε / ((D : ℝ)+1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht x hx
    simp only [qt, ite_eq_left ht.1]
    have hh := happrox x t ht.1
    have hh' : (D : ℝ)*t ≤ ε := by
      have h := (lt_div_iff₀ (by positivity : 0 < (D : ℝ)+1)).1 ht.2
      nlinarith [D.coe_nonneg]
    exact hh.trans hh'
  have hweak := complex_derivative_pairing_L1 (𝓝[>] (0 : ℝ)) qt q
    (fun x => ψ x / factor g x) K hqt' hq (integrable_div_factor g ψ hψ) hclose
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x, (ψ x / factor g x) * deriv (qt t) x) = ∫ x, ψ x * H (graph g t x) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    apply integral_congr_ae
    filter_upwards [graph_chain_ae g Q H L hg t ht hQ] with x hx
    have ht' : 0 < t := ht
    have hd : deriv (qt t) x = H (graph g t x) * factor g x := by
      simpa only [qt, ite_eq_left ht', factor] using hx.deriv
    rw [hd]
    field_simp [factor_ne_zero g x]
  have hres : Tendsto (fun t : ℝ => ∫ x, ψ x * H (graph g t x)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, (ψ x / factor g x) * deriv q x)) := hweak.congr' heq
  convert hres using 2
  apply integral_congr_ae
  filter_upwards [] with x
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Actual existence of upper graph traces for the analytic half-plane
functions of the paper. No unproved primitive assumption remains. -/
theorem upper_graph_trace (g : ℝ → ℝ) (H : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g) (hg₀ : ∀ x, 0 ≤ g x)
    (hHhol : DifferentiableOn ℂ H {z : ℂ | 0 < z.im})
    (hH : ∀ z : ℂ, g z.re < z.im → ‖H z‖ ≤ D) :
    ∃ T : ℝ → ℂ, Measurable T ∧
      (∀ x, ‖T x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      ∀ ψ : ℝ → ℂ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * T x)) := by
  obtain ⟨Q, _, hQ⟩ := Ransford.Primitive.upper_primitive H hHhol
  have hQg (z : ℂ) (hz : g z.re < z.im) : HasDerivAt Q (H z) z :=
    hQ z ((hg₀ z.re).trans_lt hz)
  obtain ⟨q, hq, _, htrace⟩ := graph_trace_of_primitive g Q H L D hg hQg hH
  refine ⟨fun x => deriv q x / factor g x, (measurable_deriv q).div (measurable_factor g), ?_, htrace⟩
  intro x
  change ‖deriv q x / factor g x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))
  rw [div_eq_mul_inv, norm_mul]
  have hb := norm_deriv_le_of_lipschitz (x₀ := x) hq
  calc
    _ ≤ ‖deriv q x‖ * 1 := mul_le_mul_of_nonneg_left (factor_inv_bound g x) (norm_nonneg _)
    _ ≤ _ := by simpa using hb

/-- Stability of the traces for primitives converging uniformly on
each compact offset graph arc. This is the stability needed in Lemma 2.3. -/
theorem graph_trace_stability_of_primitives (g : ℝ → ℝ)
    (Q H : ℕ → ℂ → ℂ) (P G : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g)
    (hQ : ∀ j z, g z.re < z.im → HasDerivAt (Q j) (H j z) z)
    (hP : ∀ z, g z.re < z.im → HasDerivAt P (G z) z)
    (hH : ∀ j z, g z.re < z.im → ‖H j z‖ ≤ D)
    (hG : ∀ z, g z.re < z.im → ‖G z‖ ≤ D)
    (hconv : ∀ t > 0, ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ uIcc a b, ‖Q j (graph g t x) - P (graph g t x)‖ ≤ ε) :
    ∃ T : ℕ → ℝ → ℂ, ∃ U : ℝ → ℂ,
      (∀ j, Measurable (T j)) ∧ Measurable U ∧
      (∀ j x, ‖T j x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ x, ‖U x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ j ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H j (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * T j x))) ∧
      (∀ ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * G (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * U x))) ∧
      (∀ ψ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * T j x) atTop
        (𝓝 (∫ x, ψ x * U x))) := by
  choose q hq hqa hqt using fun j => graph_trace_of_primitive g (Q j) (H j) L D hg (hQ j) (hH j)
  obtain ⟨p, hp, hpa, hpt⟩ := graph_trace_of_primitive g P G L D hg hP hG
  let K := D*(1+3*L)
  have hclose (a b ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in atTop, ∀ x ∈ uIcc a b, ‖q j x - p x‖ ≤ ε :=
    boundary_stability q p (fun j t x => Q j (graph g t x))
      (fun t x => P (graph g t x)) D (uIcc a b) hqa hpa
      (fun t ht ε hε => hconv t ht a b ε hε) ε he
  have hb (f : ℝ → ℂ) (hf : LipschitzWith K f) (x : ℝ) :
      ‖deriv f x / factor g x‖ ≤ (D : ℝ)*(1+3*(L : ℝ)) := by
    rw [div_eq_mul_inv, norm_mul]
    calc
      _ ≤ ‖deriv f x‖ * 1 := mul_le_mul_of_nonneg_left (factor_inv_bound g x) (norm_nonneg _)
      _ ≤ _ := by simpa [K] using norm_deriv_le_of_lipschitz (x₀ := x) hf
  refine ⟨fun j x => deriv (q j) x / factor g x, fun x => deriv p x / factor g x,
    fun j => (measurable_deriv (q j)).div (measurable_factor g),
    (measurable_deriv p).div (measurable_factor g),
    fun j => hb (q j) (hq j), hb p hp, hqt, hpt, ?_⟩
  intro ψ hψ
  have hw := complex_derivative_pairing_L1 atTop q p (fun x => ψ x / factor g x)
    K hq hp (integrable_div_factor g ψ hψ) hclose
  have he (f : ℝ → ℂ) :
      (∫ x, ψ x * (deriv f x / factor g x)) =
      ∫ x, (ψ x / factor g x) * deriv f x := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [div_eq_mul_inv]
    ring
  simpa only [he] using hw

/-- On each compact offset arc, uniformly converging holomorphic
derivatives have uniformly converging normalized primitives. A compact
convex set in the upper half-plane contains both the arc and I. -/
theorem normalized_primitive_graph_convergence (g : ℝ → ℝ) (L : ℝ≥0)
    (Q H : ℕ → ℂ → ℂ) (P G : ℂ → ℂ)
    (hg : LipschitzWith L g) (hg₀ : ∀ x, 0 ≤ g x)
    (hQ : ∀ j z, 0 < z.im → HasDerivAt (Q j) (H j z) z)
    (hP : ∀ z, 0 < z.im → HasDerivAt P (G z) z)
    (hQ₀ : ∀ j, Q j Complex.I = 0) (hP₀ : P Complex.I = 0)
    (hconv : TendstoLocallyUniformlyOn H G atTop {z : ℂ | 0 < z.im}) :
    ∀ t > 0, ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ uIcc a b, ‖Q j (graph g t x) - P (graph g t x)‖ ≤ ε := by
  intro t ht a b ε hε
  have hgc : Continuous (graph g t) := by
    unfold graph
    have hgcont : Continuous g := hg.continuous
    fun_prop
  obtain ⟨R₀, hR₀⟩ := (isCompact_uIcc.image hgc).isBounded.exists_norm_le
  let R : ℝ := max 1 R₀
  let δ : ℝ := min t 1
  have hR : 1 ≤ R := le_max_left _ _
  have hδ : 0 < δ := lt_min ht zero_lt_one
  let S : Set ℂ := closedBall 0 R ∩ {z : ℂ | δ ≤ z.im}
  have hSc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hSv : Convex ℝ S := (convex_closedBall _ _).inter (convex_halfSpace_im_ge _)
  have hSsub : S ⊆ {z : ℂ | 0 < z.im} :=
    fun _ hz => hδ.trans_le hz.2
  have hI : Complex.I ∈ S := by
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_I]
      exact hR
    · simp [δ]
  have hArc (x : ℝ) (hx : x ∈ uIcc a b) : graph g t x ∈ S := by
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₀ _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · change δ ≤ (graph g t x).im
      simp [graph, Complex.add_im, Complex.mul_im]
      exact (min_le_left t 1).trans (by linarith [hg₀ x])
  have hU : IsOpen {z : ℂ | 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hc := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv S hSsub hSc
  have hη : 0 < ε / (R+1) := div_pos hε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hc) _ hη] with j hj x hx
  have hd (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (fun w => Q j w - P w) (H j z - G z) z :=
    (hQ j z (hSsub hz)).sub (hP z (hSsub hz))
  have hder (z : ℂ) (hz : z ∈ S) :
      ‖fderiv ℂ (fun w => Q j w - P w) z‖ ≤ ε / (R+1) := by
    rw [← norm_deriv_eq_norm_fderiv, (hd z hz).deriv]
    have h := hj z hz
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h.le
  have hMv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt) hder hSv hI (hArc x hx)
  simp only [hQ₀ j, hP₀, sub_self, sub_zero] at hMv
  have hn : ‖graph g t x - Complex.I‖ ≤ R+1 := by
    have h := (hArc x hx).1
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_right h 1)
  calc
    _ ≤ (ε / (R+1)) * ‖graph g t x - Complex.I‖ := hMv
    _ ≤ (ε / (R+1)) * (R+1) := mul_le_mul_of_nonneg_left hn hη.le
    _ = ε := by field_simp

/-- Stable traces for arbitrary uniformly bounded holomorphic half-plane
functions restricted to a nonnegative Lipschitz graph. -/
theorem upper_graph_trace_stability (g : ℝ → ℝ)
    (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g) (hg₀ : ∀ x, 0 ≤ g x)
    (hHhol : ∀ j, DifferentiableOn ℂ (H j) {z : ℂ | 0 < z.im})
    (hGhol : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hH : ∀ j z, g z.re < z.im → ‖H j z‖ ≤ D)
    (hG : ∀ z, g z.re < z.im → ‖G z‖ ≤ D)
    (hconv : TendstoLocallyUniformlyOn H G atTop {z : ℂ | 0 < z.im}) :
    ∃ T : ℕ → ℝ → ℂ, ∃ U : ℝ → ℂ,
      (∀ j, Measurable (T j)) ∧ Measurable U ∧
      (∀ j x, ‖T j x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ x, ‖U x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ j ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H j (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * T j x))) ∧
      (∀ ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * G (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * U x))) ∧
      (∀ ψ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * T j x) atTop
        (𝓝 (∫ x, ψ x * U x))) := by
  choose Q hQ₀ hQ using fun j => Ransford.Primitive.upper_primitive (H j) (hHhol j)
  obtain ⟨P, hP₀, hP⟩ := Ransford.Primitive.upper_primitive G hGhol
  exact graph_trace_stability_of_primitives g Q H P G L D hg
    (fun j z hz => hQ j z ((hg₀ z.re).trans_lt hz))
    (fun z hz => hP z ((hg₀ z.re).trans_lt hz)) hH hG
    (normalized_primitive_graph_convergence g L Q H P G hg hg₀ hQ hP hQ₀ hP₀ hconv)

end Ransford.Trace

#print axioms Ransford.Trace.factor_ne_zero
#print axioms Ransford.Trace.measurable_factor
#print axioms Ransford.Trace.factor_inv_bound
#print axioms Ransford.Trace.integrable_div_factor
#print axioms Ransford.Trace.graph_trace_of_primitive
#print axioms Ransford.Trace.upper_graph_trace

#print axioms Ransford.Trace.graph_trace_stability_of_primitives

#print axioms Ransford.Trace.normalized_primitive_graph_convergence
#print axioms Ransford.Trace.upper_graph_trace_stability
