import RansfordGraphConnection
import RansfordManuscriptTrace

open Set Filter MeasureTheory Complex Metric
open scoped Topology NNReal
namespace Ransford.Analytic
open Ransford.Shift Ransford.Trace Ransford.Jump

/-- For a nonempty real closed lift A of a partial-sum bounded set,
the actual right-limit difference has zero weak radial jump on A.
This theorem uses the real series, not abstract assumed trace identities. -/
theorem actual_right_jump_zero_on_A
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (hpartial : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    Tendsto (fun t : ℝ => ∫ x, A.indicator ψ x *
      (rightF b (radial t x) + rightP b (radial (-t) x))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let d := fun x : ℝ => infDist x A
  let D : ℝ≥0 := (4*M).toNNReal
  have hD : (D : ℝ) = 4*M := Real.coe_toNNReal _ (by positivity)
  have hd : LipschitzWith 1 d := Metric.lipschitz_infDist_pt A
  have hd₀ (x : ℝ) : 0 ≤ d x := infDist_nonneg
  let H := fun j z => F a (ns j) (angleExp z)
  let G := fun z => rightF b (angleExp z)
  let J := fun j z => P a (ns j) (angleExp z)
  let K := fun z => rightP b (angleExp z)
  have hH (j : ℕ) (z : ℂ) (hz : d z.re < z.im) : ‖H j z‖ ≤ D := by
    rw [hD]
    exact upper_graph_abel_bound a A hA hne M hM hpartial (ns j) z hz
  have hJ (j : ℕ) (z : ℂ) (hz : z.im < -d z.re) : ‖J j z‖ ≤ D := by
    rw [hD]
    exact lower_graph_abel_bound a A hA hne M hM hpartial (ns j) z hz
  have hHG := rightF_halfplane_locallyUniform a b C ha hb ns hlim
  have hJK := rightP_halfplane_locallyUniform a b C ha hb ns hlim
  have hG (z : ℂ) (hz : d z.re < z.im) : ‖G z‖ ≤ D := by
    exact le_of_tendsto (hHG.tendsto_at (show z ∈ {z : ℂ | 0 < z.im} from (hd₀ _).trans_lt hz)).norm
      (Eventually.of_forall fun j => hH j z hz)
  have hK (z : ℂ) (hz : z.im < -d z.re) : ‖K z‖ ≤ D := by
    have hz' : z.im < 0 := by linarith [hd₀ z.re]
    exact le_of_tendsto (hJK.tendsto_at (show z ∈ {z : ℂ | z.im < 0} from hz')).norm
      (Eventually.of_forall fun j => hJ j z hz)
  have hupSub : Ransford.Manuscript.epigraph d ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => (hd₀ z.re).trans_lt hz
  have hdownSub : {z : ℂ | z.im < -d z.re} ⊆ {z : ℂ | z.im < 0} := by
    intro z hz
    change z.im < 0
    change z.im < -d z.re at hz
    exact hz.trans_le (neg_nonpos.mpr (hd₀ z.re))
  obtain ⟨T,U,hTm,hUm,hTb,hUb,_,_,hT,hU,hTU⟩ :=
    Ransford.Manuscript.lemma_2_3_upper d H G 1 D hd
      (fun j => (F_halfplane_hol a C ha (ns j)).mono hupSub)
      ((rightF_halfplane_hol b C hb).mono hupSub) hH hG (hHG.mono hupSub)
  obtain ⟨V,W,hVm,hWm,hVb,hWb,_,_,hV,hW,hVW⟩ :=
    Ransford.Manuscript.lemma_2_3_lower d J K 1 D hd
      (fun j => (P_halfplane_hol a (ns j)).mono hdownSub)
      ((rightP_halfplane_hol b C hb).mono hdownSub) hJ hK (hJK.mono hdownSub)
  let H₀ := fun z => F a 0 (angleExp z)
  have hH₀ (z : ℂ) (hz : d z.re < z.im) : ‖H₀ z‖ ≤ D := by
    rw [hD]
    exact upper_graph_abel_bound a A hA hne M hM hpartial 0 z hz
  have hconv₀ : TendstoLocallyUniformlyOn (fun _ : ℕ => H₀) H₀ atTop (Ransford.Manuscript.epigraph d) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    exact ⟨univ,by simp,Eventually.of_forall (fun n y hy => by simpa using hε)⟩
  obtain ⟨_,T₀,_,hT₀m,_,hT₀b,_,_,_,hT₀,_⟩ :=
    Ransford.Manuscript.lemma_2_3_upper d (fun _ => H₀) H₀ 1 D hd
      (fun _ => (F_halfplane_hol a C ha 0).mono hupSub)
      ((F_halfplane_hol a C ha 0).mono hupSub) (fun _ => hH₀) hH₀ hconv₀
  have hu (t x : ℝ) (hx : x ∈ A) : angleExp (graph d t x) = radial t x := by
    have hz : d x = 0 := infDist_zero_of_mem hx
    simp only [graph, hz, zero_add]
    exact angleExp_radial x t
  have hl (t x : ℝ) (hx : x ∈ A) : angleExp (lowerGraph d t x) = radial (-t) x := by
    have hz : d x = 0 := infDist_zero_of_mem hx
    simp only [lowerGraph, hz, zero_add]
    rw [← angleExp_radial]
    push_cast
    ring_nf
  have haF (t : ℝ) (ht : 0 < t) (n : ℕ) (x : ℝ) (hx : x ∈ A) :
      ‖F a n (radial t x)‖ ≤ D := by
    rw [hD]
    have ha' := actual_abel a A hA hne M hpartial n x t ht
    exact Ransford.abel_graph_bound M _ t _ hM ht (by rw [infDist_zero_of_mem hx]; exact ht.le)
      ((le_max_left _ _).trans ha')
  have haP (t : ℝ) (ht : 0 < t) (n : ℕ) (x : ℝ) (hx : x ∈ A) :
      ‖P a n (radial (-t) x)‖ ≤ D := by
    rw [hD]
    have ha' := actual_abel a A hA hne M hpartial n x t ht
    exact Ransford.abel_graph_bound M _ t _ hM ht (by rw [infDist_zero_of_mem hx]; exact ht.le)
      ((le_max_right _ _).trans ha')
  have hmF (n : ℕ) (t : ℝ) (ht : 0 < t) : Measurable (fun x => F a n (radial t x)) := by
    apply Continuous.measurable
    apply (actual_F_hol a C ha n).continuousOn.comp_continuous (by unfold radial; fun_prop)
    intro x
    rw [mem_ball, dist_zero_right, radial_norm, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht
  have hmP (n : ℕ) (t : ℝ) (ht : 0 < t) : Measurable (fun x => P a n (radial (-t) x)) := by
    apply Continuous.measurable
    apply (actual_P_hol a n).continuousOn.comp_continuous (by unfold radial; fun_prop)
    exact fun x => radial_ne_zero _ _
  have hupper (n : ℕ) (Q : ℝ → ℂ) (hh : ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, φ x * F a n (angleExp (graph d t x))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, φ x * Q x))) :
      ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, A.indicator φ x * F a n (radial t x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, A.indicator φ x * Q x)) := by
    intro φ hφ
    apply (hh _ (hφ.indicator hA.measurableSet)).congr'
    apply Eventually.of_forall
    intro t
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · rw [hu t x hx]
    · simp [hx]
  have hlower (n : ℕ) (Q : ℝ → ℂ) (hh : ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, φ x * P a n (angleExp (lowerGraph d t x))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, φ x * Q x))) :
      ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, A.indicator φ x * P a n (radial (-t) x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, A.indicator φ x * Q x)) := by
    intro φ hφ
    apply (hh _ (hφ.indicator hA.measurableSet)).congr'
    apply Eventually.of_forall
    intro t
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · rw [hl t x hx]
    · simp [hx]
  have hjump (j : ℕ) (φ : ℝ → ℂ) (hφ : Integrable φ) :
    (∫ x, A.indicator φ x * T j x) + (∫ x, A.indicator φ x * V j x) =
      ∫ x : ℝ, A.indicator (fun y : ℝ => φ y * Complex.exp (-(ns j : ℂ)*(y : ℂ)*Complex.I)) x * T₀ x :=
    shifted_trace_pair_identity a C ha (ns j) A hA.measurableSet D D.coe_nonneg
      (T j) (V j) T₀ φ hφ (fun _ ht _ hx => haF _ ht 0 _ hx)
      (fun _ ht _ hx => haF _ ht (ns j) _ hx)
      (fun _ ht _ hx => haP _ ht (ns j) _ hx)
      (hmF 0) (hmF (ns j)) (hmP (ns j))
      (hupper (ns j) (T j) (hT j)) (hlower (ns j) (V j) (hV j))
      (hupper 0 T₀ hT₀)
  have hzero := weak_jump_zero_of_pair A hA.measurableSet T V U W T₀ ns hns hUm hWm
    ((D : ℝ)*(1+3*(1:ℝ))) hUb hWb
    (fun φ hφ => hTU _ (hφ.indicator hA.measurableSet))
    (fun φ hφ => hVW _ (hφ.indicator hA.measurableSet)) hjump ψ hψ
  have hψ' := hψ.indicator hA.measurableSet
  have huh := hU _ hψ'
  have hwh := hW _ hψ'
  have hu' : Tendsto (fun t : ℝ => ∫ x, A.indicator ψ x * rightF b (radial t x))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, A.indicator ψ x * U x)) := by
    apply huh.congr'
    apply Eventually.of_forall
    intro t
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · change A.indicator ψ x * rightF b (angleExp (graph d t x)) = _
      rw [hu t x hx]
    · simp [hx]
  have hw' : Tendsto (fun t : ℝ => ∫ x, A.indicator ψ x * rightP b (radial (-t) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, A.indicator ψ x * W x)) := by
    apply hwh.congr'
    apply Eventually.of_forall
    intro t
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · change A.indicator ψ x * rightP b (angleExp (lowerGraph d t x)) = _
      rw [hl t x hx]
    · simp [hx]
  have hIU := hψ'.mul_bdd hUm.aestronglyMeasurable (Eventually.of_forall hUb)
  have hIW := hψ'.mul_bdd hWm.aestronglyMeasurable (Eventually.of_forall hWb)
  rw [show (∫ x, A.indicator ψ x*(U x+W x)) =
      (∫ x, A.indicator ψ x*U x)+(∫ x, A.indicator ψ x*W x) by
        simp only [mul_add, integral_add hIU hIW]] at hzero
  have hsum := hu'.add hw'
  rw [hzero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hInt (q : ℝ → ℂ) (hq : Measurable q) (hqb : ∀ x ∈ A, ‖q x‖ ≤ D) :
      Integrable (fun x => A.indicator ψ x * q x) := by
    apply Integrable.mono' (hψ.norm.const_mul (D : ℝ)) (hψ'.aestronglyMeasurable.mul hq.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖A.indicator ψ x * q x‖ ≤ (D : ℝ)*‖ψ x‖
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, norm_mul, mul_comm (D : ℝ)]
      exact mul_le_mul_of_nonneg_left (hqb x hx) (norm_nonneg _)
    · simp [hx, mul_nonneg D.coe_nonneg (norm_nonneg _)]
  have hf (x : ℝ) (hx : x ∈ A) : ‖rightF b (radial t x)‖ ≤ D := by
    rw [← angleExp_radial]
    apply hG
    simp [d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, infDist_zero_of_mem hx]
    exact ht
  have hp (x : ℝ) (hx : x ∈ A) : ‖rightP b (radial (-t) x)‖ ≤ D := by
    rw [← angleExp_radial]
    apply hK
    simp [d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, infDist_zero_of_mem hx]
    exact ht
  have hm₁ : Measurable (fun x => rightF b (radial t x)) := by
    apply Continuous.measurable
    apply (rightF_hol b C hb).continuousOn.comp_continuous (by unfold radial; fun_prop)
    intro x
    rw [mem_ball, dist_zero_right, radial_norm, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht
  have hm₂ : Measurable (fun x => rightP b (radial (-t) x)) := by
    apply Continuous.measurable
    apply (rightP_hol b C hb).continuousOn.comp_continuous (by unfold radial; fun_prop)
    intro x
    change 1 < ‖radial (-t) x‖
    rw [radial_norm, neg_neg, Real.one_lt_exp_iff]
    exact ht
  simp only [mul_add, integral_add (hInt _ hm₁ hf) (hInt _ hm₂ hp)]

end Ransford.Analytic

#print axioms Ransford.Analytic.actual_right_jump_zero_on_A
