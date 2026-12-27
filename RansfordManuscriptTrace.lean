import RansfordManuscriptGraph
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators NNReal ComplexConjugate
noncomputable section
namespace Ransford.Manuscript
open Ransford.Trace
set_option maxHeartbeats 1000000

/-- Weak L∞ limits retain the original sharp bound D, not a larger
Lipschitz-constant dependent bound. -/
theorem weak_trace_sharp_bound (T : ℝ → ℂ) (B D : ℝ) (hB : ∀ x, ‖T x‖ ≤ B)
    (hD : 0 ≤ D) (hTm : Measurable T) (H : ℝ → ℝ → ℂ)
    (hH : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ‖H t x‖ ≤ D)
    (hweak : ∀ ψ : ℝ → ℂ, Integrable ψ →
      Tendsto (fun t => ∫ x, ψ x * H t x) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, ψ x * T x))) :
    ∀ᵐ x : ℝ, ‖T x‖ ≤ D := by
  have hset (S : Set ℝ) (hS : MeasurableSet S) (hfin : volume S < ⊤) :
      (∫ x in S, ‖T x‖^2) ≤ ∫ x in S, D*‖T x‖ := by
    let ψ : ℝ → ℂ := S.indicator (fun x => conj (T x))
    have hψ : Integrable ψ := by
      apply (integrable_indicator_iff hS).mpr
      apply Integrable.mono' (integrableOn_const (C := B) hfin.ne)
        ((Complex.continuous_conj.measurable.comp hTm).aestronglyMeasurable)
      exact ae_of_all _ (fun x => by simpa using hB x)
    have hlim : Tendsto (fun t => ‖∫ x, ψ x * H t x‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖∫ x, ψ x * T x‖) := (hweak ψ hψ).norm
    have hineq : ‖∫ x, ψ x * T x‖ ≤ ∫ x, D*‖ψ x‖ := by
      apply le_of_tendsto hlim
      filter_upwards [hH] with t ht
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (hψ.norm.const_mul D)
      exact ae_of_all _ (fun x => by change ‖ψ x * H t x‖ ≤ D * ‖ψ x‖; rw [norm_mul,mul_comm D]; exact mul_le_mul_of_nonneg_left (ht x) (norm_nonneg _))
    have he : (fun x => ψ x*T x) = fun x => ((S.indicator (fun y => ‖T y‖^2) x : ℝ) : ℂ) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [ψ,indicator_of_mem hx,← normSq_eq_conj_mul_self,normSq_eq_norm_sq]
      · simp [ψ,hx]
    have he₂ : (fun x => D*‖ψ x‖) = S.indicator (fun x => D*‖T x‖) := by
      funext x
      by_cases hx : x ∈ S <;> simp [ψ,hx]
    rw [he,integral_complex_ofReal,Complex.norm_real,he₂,integral_indicator hS,integral_indicator hS] at hineq
    exact (le_abs_self _).trans hineq
  have hlocal (n : ℕ) : ∀ᵐ x : ℝ, x ∈ Icc (-(n:ℝ)) (n:ℝ) → ‖T x‖ ≤ D := by
    let I := Icc (-(n:ℝ)) (n:ℝ)
    have hI : MeasurableSet I := measurableSet_Icc
    have hfin : volume I < ⊤ := isCompact_Icc.measure_lt_top
    let f := I.indicator (fun x => ‖T x‖^2)
    let q := I.indicator (fun x => D*‖T x‖)
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hf : Integrable f := by
      apply (integrable_indicator_iff hI).mpr
      apply Integrable.mono' (integrableOn_const (C := B^2) hfin.ne) ((hTm.norm.pow_const 2).aestronglyMeasurable)
      exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hB x)
    have hq : Integrable q := by
      apply (integrable_indicator_iff hI).mpr
      apply Integrable.mono' (integrableOn_const (C := D*B) hfin.ne) ((hTm.norm.const_mul D).aestronglyMeasurable)
      exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hB x)
    have hle := ae_le_of_forall_setIntegral_le hf hq (fun S hS _ => by
      change (∫ x in S, I.indicator (fun y => ‖T y‖^2) x) ≤ ∫ x in S, I.indicator (fun y => D*‖T y‖) x
      rw [integral_indicator hI,integral_indicator hI,Measure.restrict_restrict hI]
      exact hset (I∩S) (hI.inter hS) ((measure_mono inter_subset_left).trans_lt hfin))
    filter_upwards [hle] with x hx hxI
    change f x ≤ q x at hx
    have hx' : x ∈ I := hxI
    simp only [f,q,indicator_of_mem hx'] at hx
    by_contra! hn
    nlinarith [mul_pos (show 0 < ‖T x‖ from hD.trans_lt hn) (sub_pos.mpr hn)]
  filter_upwards [ae_all_iff.2 hlocal] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact hx n (abs_le.mp hn.le)

/-- Lemma 2.3 exactly on a Lipschitz epigraph: normalized primitives,
weak traces, sharp bound and stability for locally uniform convergence. -/
theorem lemma_2_3_upper (g : ℝ → ℝ) (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g)
    (hHhol : ∀ j, DifferentiableOn ℂ (H j) (epigraph g))
    (hGhol : DifferentiableOn ℂ G (epigraph g))
    (hH : ∀ j z, z ∈ epigraph g → ‖H j z‖ ≤ D)
    (hG : ∀ z, z ∈ epigraph g → ‖G z‖ ≤ D)
    (hconv : TendstoLocallyUniformlyOn H G atTop (epigraph g)) :
    ∃ T : ℕ → ℝ → ℂ, ∃ U : ℝ → ℂ,
      (∀ j, Measurable (T j)) ∧ Measurable U ∧
      (∀ j x, ‖T j x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ x, ‖U x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ j, ∀ᵐ x : ℝ, ‖T j x‖ ≤ (D : ℝ)) ∧
      (∀ᵐ x : ℝ, ‖U x‖ ≤ (D : ℝ)) ∧
      (∀ j ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H j (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * T j x))) ∧
      (∀ ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * G (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * U x))) ∧
      (∀ ψ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * T j x) atTop
        (𝓝 (∫ x, ψ x * U x))) := by
  choose Q hQ₀ hQ using fun j => graph_primitive g hg.continuous (H j) (hHhol j)
  obtain ⟨P,hP₀,hP⟩ := graph_primitive g hg.continuous G hGhol
  obtain ⟨T,U,hTm,hUm,hTb,hUb,hT,hU,hTU⟩ :=
    graph_trace_stability_of_primitives g Q H P G L D hg hQ hP hH hG
      (graph_primitive_convergence g hg.continuous Q H P G hQ hP hQ₀ hP₀ hconv)
  have hgraph (t : ℝ) (ht : 0 < t) (x : ℝ) : graph g t x ∈ epigraph g := by
    simp [graph,epigraph,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,ht]
  refine ⟨T,U,hTm,hUm,hTb,hUb,?_,?_,hT,hU,hTU⟩
  · intro j
    apply weak_trace_sharp_bound (T j) _ D (hTb j) D.coe_nonneg (hTm j)
      (fun t x => H j (graph g t x)) ?_ (hT j)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht x
    exact hH j _ (hgraph t ht x)
  · apply weak_trace_sharp_bound U _ D hUb D.coe_nonneg hUm
      (fun t x => G (graph g t x)) ?_ hU
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht x
    exact hG _ (hgraph t ht x)

set_option maxHeartbeats 200000 in
theorem lemma_2_3_lower (g : ℝ → ℝ)
    (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g)
    (hHhol : ∀ j, DifferentiableOn ℂ (H j) {z : ℂ | z.im < -g z.re})
    (hGhol : DifferentiableOn ℂ G {z : ℂ | z.im < -g z.re})
    (hH : ∀ j z, z.im < -g z.re → ‖H j z‖ ≤ D)
    (hG : ∀ z, z.im < -g z.re → ‖G z‖ ≤ D)
    (hconv : TendstoLocallyUniformlyOn H G atTop {z : ℂ | z.im < -g z.re}) :
    ∃ T : ℕ → ℝ → ℂ, ∃ U : ℝ → ℂ,
      (∀ j, Measurable (T j)) ∧ Measurable U ∧
      (∀ j x, ‖T j x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ x, ‖U x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ j, ∀ᵐ x : ℝ, ‖T j x‖ ≤ (D : ℝ)) ∧
      (∀ᵐ x : ℝ, ‖U x‖ ≤ (D : ℝ)) ∧
      (∀ j ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H j (lowerGraph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * T j x))) ∧
      (∀ ψ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * G (lowerGraph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x * U x))) ∧
      (∀ ψ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * T j x) atTop
        (𝓝 (∫ x, ψ x * U x))) := by
  let gr := fun x : ℝ => g (-x)
  let Hr := fun j z => H j (-z)
  let Gr := fun z => G (-z)
  have hgr : LipschitzWith L gr := by
    simpa [gr, Function.comp_def] using hg.comp (isometry_neg.lipschitzWith)
  have hmaps : MapsTo (fun z : ℂ => -z) (epigraph gr) {z : ℂ | z.im < -g z.re} := by
    intro z hz
    simpa [epigraph,gr] using hz
  have hneg : DifferentiableOn ℂ (fun z : ℂ => -z) (epigraph gr) :=
    (differentiable_id.neg).differentiableOn
  have hHrhol (j : ℕ) : DifferentiableOn ℂ (Hr j) (epigraph gr) :=
    (hHhol j).comp hneg hmaps
  have hGrhol : DifferentiableOn ℂ Gr (epigraph gr) := hGhol.comp hneg hmaps
  have hHr (j : ℕ) (z : ℂ) (hz : gr z.re < z.im) : ‖Hr j z‖ ≤ D := by
    apply hH
    simpa [gr] using hz
  have hGr (z : ℂ) (hz : gr z.re < z.im) : ‖Gr z‖ ≤ D := by
    apply hG
    simpa [gr] using hz
  have hc : TendstoLocallyUniformlyOn Hr Gr atTop (epigraph gr) :=
    hconv.comp _ hmaps continuous_neg.continuousOn
  obtain ⟨T, U, hTm, hUm, hTc, hUc, hTb, hUb, hT, hU, hTU⟩ :=
    lemma_2_3_upper gr Hr Gr L D hgr hHrhol hGrhol hHr hGr hc
  have hTb' (j : ℕ) : ∀ᵐ x : ℝ, ‖T j (-x)‖ ≤ (D : ℝ) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (p := fun x => ‖T j x‖ ≤ (D : ℝ)) (hTb j)
  have hUb' : ∀ᵐ x : ℝ, ‖U (-x)‖ ≤ (D : ℝ) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (p := fun x => ‖U x‖ ≤ (D : ℝ)) hUb
  refine ⟨fun j x => T j (-x), fun x => U (-x),
    fun j => (hTm j).comp measurable_neg, hUm.comp measurable_neg,fun j x => hTc j (-x),fun x => hUc (-x),hTb',hUb', ?_, ?_, ?_⟩
  · intro j ψ hψ
    have hrψ : Integrable (fun x : ℝ => ψ (-x)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hψ
    have h := hT j _ hrψ
    have he (t : ℝ) : (∫ x, ψ (-x) * Hr j (graph gr t x)) =
        ∫ x, ψ x * H j (lowerGraph g t x) := by
      rw [← integral_neg_eq_self (fun x => ψ (-x) * Hr j (graph gr t x)) volume]
      simp [Hr, gr, graph_neg_reflect]
    have hu : (∫ x, ψ (-x) * T j x) = ∫ x, ψ x * T j (-x) := by
      rw [← integral_neg_eq_self (fun x => ψ (-x) * T j x) volume]
      simp
    simpa only [he, hu] using h
  · intro ψ hψ
    have hrψ : Integrable (fun x : ℝ => ψ (-x)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hψ
    have h := hU _ hrψ
    have he (t : ℝ) : (∫ x, ψ (-x) * Gr (graph gr t x)) =
        ∫ x, ψ x * G (lowerGraph g t x) := by
      rw [← integral_neg_eq_self (fun x => ψ (-x) * Gr (graph gr t x)) volume]
      simp [Gr, gr, graph_neg_reflect]
    have hu : (∫ x, ψ (-x) * U x) = ∫ x, ψ x * U (-x) := by
      rw [← integral_neg_eq_self (fun x => ψ (-x) * U x) volume]
      simp
    simpa only [he, hu] using h
  · intro ψ hψ
    have hrψ : Integrable (fun x : ℝ => ψ (-x)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hψ
    have h := hTU _ hrψ
    have he (f : ℝ → ℂ) : (∫ x, ψ (-x) * f x) = ∫ x, ψ x * f (-x) := by
      rw [← integral_neg_eq_self (fun x => ψ (-x) * f x) volume]
      simp
    simpa only [he] using h

/-- Single-function existence, as in the first assertion of Lemma 2.3. -/
theorem lemma_2_3_upper_exists (g : ℝ → ℝ) (H : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g) (hHhol : DifferentiableOn ℂ H (epigraph g))
    (hH : ∀ z ∈ epigraph g, ‖H z‖ ≤ D) :
    ∃ T : ℝ → ℂ, Measurable T ∧ (∀ᵐ x : ℝ, ‖T x‖ ≤ (D : ℝ)) ∧
      ∀ ψ : ℝ → ℂ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H (graph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x*T x)) := by
  have hc : TendstoLocallyUniformlyOn (fun _ : ℕ => H) H atTop (epigraph g) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    exact ⟨univ,by simp,Eventually.of_forall (fun n y hy => by simpa using hε)⟩
  obtain ⟨T,U,_,hUm,_,_,_,hUb,_,hU,_⟩ := lemma_2_3_upper g (fun _ => H) H L D hg
    (fun _ => hHhol) hHhol (fun _ => hH) hH hc
  exact ⟨U,hUm,hUb,hU⟩

theorem lemma_2_3_lower_exists (g : ℝ → ℝ) (H : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g) (hHhol : DifferentiableOn ℂ H {z : ℂ | z.im < -g z.re})
    (hH : ∀ z : ℂ, z.im < -g z.re → ‖H z‖ ≤ D) :
    ∃ T : ℝ → ℂ, Measurable T ∧ (∀ᵐ x : ℝ, ‖T x‖ ≤ (D : ℝ)) ∧
      ∀ ψ : ℝ → ℂ, Integrable ψ →
        Tendsto (fun t : ℝ => ∫ x, ψ x * H (lowerGraph g t x)) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ x, ψ x*T x)) := by
  have hc : TendstoLocallyUniformlyOn (fun _ : ℕ => H) H atTop {z : ℂ | z.im < -g z.re} := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    exact ⟨univ,by simp,Eventually.of_forall (fun n y hy => by simpa using hε)⟩
  obtain ⟨T,U,_,hUm,_,_,_,hUb,_,hU,_⟩ := lemma_2_3_lower g (fun _ => H) H L D hg
    (fun _ => hHhol) hHhol (fun _ => hH) hH hc
  exact ⟨U,hUm,hUb,hU⟩

end Ransford.Manuscript
#print axioms Ransford.Manuscript.weak_trace_sharp_bound
#print axioms Ransford.Manuscript.lemma_2_3_upper

#print axioms Ransford.Manuscript.lemma_2_3_lower

#print axioms Ransford.Manuscript.lemma_2_3_upper_exists
#print axioms Ransford.Manuscript.lemma_2_3_lower_exists
