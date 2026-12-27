import RansfordLowerTrace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory Complex
open scoped Topology NNReal
namespace Ransford.Jump

/-- The Riemann-Lebesgue limit with the manuscript's angular normalization. -/
theorem angular_RL (f : ℝ → ℂ) (ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop) :
    Tendsto (fun j : ℕ => ∫ x : ℝ, Complex.exp (-(ns j : ℂ) * (x : ℂ) * Complex.I) * f x)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun j : ℕ => (ns j : ℝ) / (2*Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact f).comp hc
  convert h using 1
  funext j
  simp only [Function.comp_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 1
  push_cast
  field_simp

/-- Uniform error on the tested set implies weak integral error zero.
This controls the finite Laurent-polynomial error in the shifted jump. -/
theorem uniform_error_pair_zero (S : Set ℝ) (_hS : MeasurableSet S)
    (E : ℝ → ℝ → ℂ) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (herr : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ‖E t x‖ ≤ ε) :
    Tendsto (fun t : ℝ => ∫ x, S.indicator ψ x * E t x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let C := ∫ x, ‖ψ x‖
  have hC : 0 ≤ C := integral_nonneg (fun x => norm_nonneg (ψ x))
  have hδ : 0 < ε / (C+1) := div_pos he (by linarith)
  filter_upwards [herr _ hδ] with t ht
  rw [dist_zero_right]
  have hbound : ‖∫ x, S.indicator ψ x * E t x‖ ≤ (ε/(C+1))*C := by
    dsimp [C]
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.norm_integral_le_of_norm_le (hψ.norm.const_mul _)
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul, mul_comm (ε / (C+1))]
      exact mul_le_mul_of_nonneg_left (ht x hx) (norm_nonneg _)
    · simp only [indicator_of_notMem hx, zero_mul, norm_zero]
      exact mul_nonneg hδ.le (norm_nonneg _)
  apply hbound.trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C+1)]
  nlinarith

/-- Abstract weak jump cancellation: once the shifted traces agree on
A up to the oscillatory factor, the limit jump vanishes there. -/
theorem weak_jump_zero (S : Set ℝ) (hS : MeasurableSet S)
    (T V : ℕ → ℝ → ℂ) (U W T₀ : ℝ → ℂ) (ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hTm : ∀ j, Measurable (T j)) (hVm : ∀ j, Measurable (V j))
    (hUm : Measurable U) (hWm : Measurable W)
    (M : ℝ)
    (hTb : ∀ j x, ‖T j x‖ ≤ M) (hVb : ∀ j x, ‖V j x‖ ≤ M)
    (hUb : ∀ x, ‖U x‖ ≤ M) (hWb : ∀ x, ‖W x‖ ≤ M)
    (hT : ∀ ψ : ℝ → ℂ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * T j x) atTop
      (𝓝 (∫ x, ψ x * U x)))
    (hV : ∀ ψ : ℝ → ℂ, Integrable ψ → Tendsto (fun j => ∫ x, ψ x * V j x) atTop
      (𝓝 (∫ x, ψ x * W x)))
    (hjump : ∀ j, ∀ᵐ x ∂volume, x ∈ S →
      T j x + V j x = Complex.exp (-(ns j : ℂ) * (x : ℂ) * Complex.I) * T₀ x) :
    ∀ ψ : ℝ → ℂ, Integrable ψ → (∫ x, S.indicator ψ x * (U x + W x)) = 0 := by
  intro ψ hψ
  let φ := S.indicator ψ
  have hφ : Integrable φ := hψ.indicator hS
  have hT' := hT φ hφ
  have hV' := hV φ hφ
  have hIT (j : ℕ) : Integrable (fun x => φ x * T j x) :=
    hφ.mul_bdd (hTm j).aestronglyMeasurable (Eventually.of_forall (hTb j))
  have hIV (j : ℕ) : Integrable (fun x => φ x * V j x) :=
    hφ.mul_bdd (hVm j).aestronglyMeasurable (Eventually.of_forall (hVb j))
  have hIU : Integrable (fun x => φ x * U x) :=
    hφ.mul_bdd hUm.aestronglyMeasurable (Eventually.of_forall hUb)
  have hIW : Integrable (fun x => φ x * W x) :=
    hφ.mul_bdd hWm.aestronglyMeasurable (Eventually.of_forall hWb)
  have he (j : ℕ) : (∫ x, φ x * (T j x + V j x)) =
      (∫ x, φ x * T j x) + (∫ x, φ x * V j x) := by
    simp only [mul_add, integral_add (hIT j) (hIV j)]
  have he' : (∫ x, φ x * (U x + W x)) = (∫ x, φ x * U x) + (∫ x, φ x * W x) := by
    simp only [mul_add, integral_add hIU hIW]
  have hlim : Tendsto (fun j => ∫ x, φ x * (T j x + V j x)) atTop
      (𝓝 (∫ x, φ x * (U x + W x))) := by
    simpa only [he, he'] using hT'.add hV'
  have heq (j : ℕ) : (∫ x, φ x * (T j x + V j x)) =
      ∫ x : ℝ, Complex.exp (-(ns j : ℂ) * (x : ℂ) * Complex.I) * (φ x * T₀ x) := by
    apply integral_congr_ae
    filter_upwards [hjump j] with x hx
    by_cases hxs : x ∈ S
    · rw [hx hxs]
      ring
    · simp [φ, hxs]
  have hzero : Tendsto (fun j => ∫ x, φ x * (T j x + V j x)) atTop (𝓝 0) := by
    simpa only [heq] using angular_RL (fun x => φ x * T₀ x) ns hn
  exact tendsto_nhds_unique hlim hzero

/-- Riemann-Lebesgue cancellation directly from the shifted identity
in integral form, thus avoiding an unnecessary pointwise trace assertion. -/
theorem weak_jump_zero_of_pair (S : Set ℝ) (hS : MeasurableSet S)
    (T V : ℕ → ℝ → ℂ) (U W T₀ : ℝ → ℂ) (ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hUm : Measurable U) (hWm : Measurable W)
    (M : ℝ) (hUb : ∀ x, ‖U x‖ ≤ M) (hWb : ∀ x, ‖W x‖ ≤ M)
    (hT : ∀ ψ : ℝ → ℂ, Integrable ψ →
      Tendsto (fun j => ∫ x, S.indicator ψ x * T j x) atTop (𝓝 (∫ x, S.indicator ψ x * U x)))
    (hV : ∀ ψ : ℝ → ℂ, Integrable ψ →
      Tendsto (fun j => ∫ x, S.indicator ψ x * V j x) atTop (𝓝 (∫ x, S.indicator ψ x * W x)))
    (hjump : ∀ j (ψ : ℝ → ℂ), Integrable ψ →
      (∫ x, S.indicator ψ x * T j x) + (∫ x, S.indicator ψ x * V j x) =
      ∫ x : ℝ, S.indicator (fun y : ℝ => ψ y *
        Complex.exp (-(ns j : ℂ)*(y : ℂ)*Complex.I)) x * T₀ x) :
    ∀ ψ : ℝ → ℂ, Integrable ψ → (∫ x, S.indicator ψ x * (U x + W x)) = 0 := by
  intro ψ hψ
  have hlim := (hT ψ hψ).add (hV ψ hψ)
  have he (j : ℕ) :
      (∫ x, S.indicator ψ x * T j x) + (∫ x, S.indicator ψ x * V j x) =
      ∫ x : ℝ, Complex.exp (-(ns j : ℂ)*(x : ℂ)*Complex.I) * (S.indicator ψ x * T₀ x) := by
    rw [hjump j ψ hψ]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      ring
    · simp [hx]
  have hzero : Tendsto (fun j =>
      (∫ x, S.indicator ψ x * T j x) + (∫ x, S.indicator ψ x * V j x)) atTop (𝓝 0) := by
    simpa only [he] using angular_RL (fun x => S.indicator ψ x * T₀ x) ns hn
  have h0 := tendsto_nhds_unique hlim hzero
  have hφ := hψ.indicator hS
  have hIU := hφ.mul_bdd hUm.aestronglyMeasurable (Eventually.of_forall hUb)
  have hIW := hφ.mul_bdd hWm.aestronglyMeasurable (Eventually.of_forall hWb)
  simpa only [mul_add, integral_add hIU hIW] using h0

/-- Dominated convergence of the contribution outside the singular set. -/
theorem complement_pair_vanish (S : Set ℝ) (hS : MeasurableSet S)
    (D : ℝ → ℝ → ℂ) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (M : ℝ) (hM : 0 ≤ M)
    (hDm : ∀ t > 0, Measurable (D t))
    (hDb : ∀ t > 0, ∀ x ∉ S, ψ x ≠ 0 → ‖D t x‖ ≤ M)
    (hDlim : ∀ x ∉ S, ψ x ≠ 0 → Tendsto (fun t : ℝ => D t x) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ x, Sᶜ.indicator ψ x * D t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F := fun t x => Sᶜ.indicator ψ x * D t x
  have h : Tendsto (fun t : ℝ => ∫ x, F t x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => M * ‖ψ x‖)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact (hψ.indicator hS.compl).aestronglyMeasurable.mul (hDm t ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      filter_upwards [] with x
      by_cases hx : x ∈ S
      · simp [F, hx, mul_nonneg hM (norm_nonneg _)]
      · by_cases hψx : ψ x = 0
        · simp [F, hx, hψx]
        · simp only [F, indicator_of_mem (mem_compl hx), norm_mul]
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left (hDb t ht x hx hψx) (norm_nonneg _)
    · exact hψ.norm.const_mul M
    · filter_upwards [] with x
      by_cases hx : x ∈ S
      · simp [F, hx]
      · by_cases hψx : ψ x = 0
        · simp [F, hx, hψx]
        · simpa [F, hx] using (tendsto_const_nhds.mul (hDlim x hx hψx) :
            Tendsto (fun t : ℝ => ψ x * D t x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ x * 0)))
  simpa [F] using h

/-- If the trace contribution on S is zero and the difference tends
pointwise to zero off S, the full localized radial jump has weak limit zero. -/
theorem local_pair_vanish (S : Set ℝ) (hS : MeasurableSet S)
    (D : ℝ → ℝ → ℂ) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (M : ℝ) (hM : 0 ≤ M)
    (hDm : ∀ t > 0, Measurable (D t))
    (hDb : ∀ t > 0, ∀ x, ψ x ≠ 0 → ‖D t x‖ ≤ M)
    (hDlim : ∀ x ∉ S, ψ x ≠ 0 → Tendsto (fun t : ℝ => D t x) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htrace : Tendsto (fun t : ℝ => ∫ x, S.indicator ψ x * D t x)
       (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ x, ψ x * D t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcomp := complement_pair_vanish S hS D ψ hψ M hM hDm
    (fun t ht x _ hx => hDb t ht x hx) hDlim
  have hsum := htrace.add hcomp
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hi (A : Set ℝ) (hA : MeasurableSet A) : Integrable (fun x => A.indicator ψ x * D t x) := by
    apply Integrable.mono' (hψ.norm.const_mul M)
      ((hψ.indicator hA).aestronglyMeasurable.mul (hDm t ht).aestronglyMeasurable)
    filter_upwards [] with x
    change ‖A.indicator ψ x * D t x‖ ≤ M * ‖ψ x‖
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, norm_mul]
      by_cases hψx : ψ x = 0
      · simp [hψx]
      · rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hDb t ht x hψx) (norm_nonneg _)
    · simp [indicator_of_notMem hx, mul_nonneg hM (norm_nonneg _)]
  rw [← integral_add (hi S hS) (hi Sᶜ hS.compl)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ S <;> simp [hx]

end Ransford.Jump

#print axioms Ransford.Jump.angular_RL
#print axioms Ransford.Jump.weak_jump_zero
#print axioms Ransford.Jump.complement_pair_vanish

#print axioms Ransford.Jump.local_pair_vanish

#print axioms Ransford.Jump.uniform_error_pair_zero

#print axioms Ransford.Jump.weak_jump_zero_of_pair
