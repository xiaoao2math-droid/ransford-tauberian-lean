import RansfordWeakTrace
import Mathlib.MeasureTheory.Group.Integral

open Set Filter MeasureTheory Complex
open scoped Topology NNReal
namespace Ransford.Trace

def lowerGraph (g : ℝ → ℝ) (t x : ℝ) : ℂ :=
  (x : ℂ) - Complex.I * ((g x + t : ℝ) : ℂ)

theorem graph_neg_reflect (g : ℝ → ℝ) (t x : ℝ) :
    -graph (fun v => g (-v)) t (-x) = lowerGraph g t x := by
  simp [graph, lowerGraph, sub_eq_add_neg, add_comm]

theorem integral_neg_pair (ψ f : ℝ → ℂ) :
    (∫ x, ψ (-x) * f (-x)) = ∫ x, ψ x * f x :=
  integral_neg_eq_self (fun x => ψ x * f x) volume

theorem lower_graph_trace_stability (g : ℝ → ℝ)
    (H : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (L D : ℝ≥0)
    (hg : LipschitzWith L g) (hg₀ : ∀ x, 0 ≤ g x)
    (hHhol : ∀ j, DifferentiableOn ℂ (H j) {z : ℂ | z.im < 0})
    (hGhol : DifferentiableOn ℂ G {z : ℂ | z.im < 0})
    (hH : ∀ j z, z.im < -g z.re → ‖H j z‖ ≤ D)
    (hG : ∀ z, z.im < -g z.re → ‖G z‖ ≤ D)
    (hconv : TendstoLocallyUniformlyOn H G atTop {z : ℂ | z.im < 0}) :
    ∃ T : ℕ → ℝ → ℂ, ∃ U : ℝ → ℂ,
      (∀ j, Measurable (T j)) ∧ Measurable U ∧
      (∀ j x, ‖T j x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
      (∀ x, ‖U x‖ ≤ (D : ℝ)*(1+3*(L : ℝ))) ∧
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
  have hg₀' : ∀ x, 0 ≤ gr x := fun x => hg₀ (-x)
  have hmaps : MapsTo (fun z : ℂ => -z) {z : ℂ | 0 < z.im} {z : ℂ | z.im < 0} := by
    intro z hz
    simpa using hz
  have hneg : DifferentiableOn ℂ (fun z : ℂ => -z) {z : ℂ | 0 < z.im} :=
    (differentiable_id.neg).differentiableOn
  have hHrhol (j : ℕ) : DifferentiableOn ℂ (Hr j) {z : ℂ | 0 < z.im} :=
    (hHhol j).comp hneg hmaps
  have hGrhol : DifferentiableOn ℂ Gr {z : ℂ | 0 < z.im} := hGhol.comp hneg hmaps
  have hHr (j : ℕ) (z : ℂ) (hz : gr z.re < z.im) : ‖Hr j z‖ ≤ D := by
    apply hH
    simpa [gr] using hz
  have hGr (z : ℂ) (hz : gr z.re < z.im) : ‖Gr z‖ ≤ D := by
    apply hG
    simpa [gr] using hz
  have hc : TendstoLocallyUniformlyOn Hr Gr atTop {z : ℂ | 0 < z.im} :=
    hconv.comp _ hmaps continuous_neg.continuousOn
  obtain ⟨T, U, hTm, hUm, hTb, hUb, hT, hU, hTU⟩ :=
    upper_graph_trace_stability gr Hr Gr L D hgr hg₀' hHrhol hGrhol hHr hGr hc
  refine ⟨fun j x => T j (-x), fun x => U (-x),
    fun j => (hTm j).comp measurable_neg, hUm.comp measurable_neg,
    fun j x => hTb j (-x), fun x => hUb (-x), ?_, ?_, ?_⟩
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

end Ransford.Trace

#print axioms Ransford.Trace.graph_neg_reflect
#print axioms Ransford.Trace.integral_neg_pair
#print axioms Ransford.Trace.lower_graph_trace_stability
