import RansfordRegular
import RansfordLowerTrace
import RansfordJump

/-!
# Connect the actual Taylor/Laurent functions to the weak graph-trace theorems
-/
open Set Filter MeasureTheory Complex Metric
open scoped Topology NNReal
namespace Ransford.Analytic
open Ransford.Shift
open Ransford.Trace

noncomputable def angleExp (z : ℂ) : ℂ := Complex.exp (Complex.I * z)

theorem angleExp_norm (z : ℂ) : ‖angleExp z‖ = Real.exp (-z.im) := by
  rw [angleExp, Complex.norm_exp]
  simp [Complex.mul_re]

theorem angleExp_radial (x t : ℝ) :
    angleExp ((x : ℂ) + Complex.I * (t : ℂ)) = radial t x := by
  unfold angleExp radial
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

theorem radial_exp_mul (t x : ℝ) :
    radial t x = (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
  rw [radial, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem radial_exterior_inv (t x : ℝ) :
    (radial (-t) x)⁻¹ = (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  have h := radial_inv_pow (-t) x 1
  simpa [mul_comm] using h

/-- The actual Taylor and Laurent series satisfy the already
verified Abel estimate, in the radial parametrization. -/
theorem actual_abel (a : ℕ → ℂ) (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (M : ℝ) (h : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (n : ℕ) (x t : ℝ) (ht : 0 < t) :
    max ‖F a n (radial t x)‖ ‖P a n (radial (-t) x)‖
       ≤ 2*M*(1 + infDist x A / (Real.exp t - 1)) := by
  have ha := Ransford.abel_two_sided a A hA hne M h n x t ht
  rw [F, radial_exp_mul, P_eq_backward _ _ _ (radial_ne_zero _ _), radial_exterior_inv]
  exact ha

theorem upper_exp_maps : MapsTo angleExp {z : ℂ | 0 < z.im} (ball 0 1) := by
  intro z hz
  rw [mem_ball, dist_zero_right, angleExp_norm, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr hz

theorem lower_exp_maps : MapsTo angleExp {z : ℂ | z.im < 0} {z : ℂ | 1 < ‖z‖} := by
  intro z hz
  change 1 < ‖angleExp z‖
  rw [angleExp_norm, Real.one_lt_exp_iff]
  exact neg_pos.mpr hz

theorem angleExp_differentiable : Differentiable ℂ angleExp := by unfold angleExp; fun_prop

theorem F_halfplane_hol (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (n : ℕ) :
    DifferentiableOn ℂ (fun z => F a n (angleExp z)) {z : ℂ | 0 < z.im} :=
  (actual_F_hol a C ha n).comp angleExp_differentiable.differentiableOn upper_exp_maps

theorem P_halfplane_hol (a : ℕ → ℂ) (n : ℕ) :
    DifferentiableOn ℂ (fun z => P a n (angleExp z)) {z : ℂ | z.im < 0} :=
  (actual_P_hol a n).comp angleExp_differentiable.differentiableOn
    (fun _ _ => Complex.exp_ne_zero _)

theorem rightF_halfplane_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (fun z => rightF b (angleExp z)) {z : ℂ | 0 < z.im} :=
  (rightF_hol b C hb).comp angleExp_differentiable.differentiableOn upper_exp_maps

theorem rightP_halfplane_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (fun z => rightP b (angleExp z)) {z : ℂ | z.im < 0} :=
  (rightP_hol b C hb).comp angleExp_differentiable.differentiableOn lower_exp_maps

theorem rightF_halfplane_locallyUniform (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    TendstoLocallyUniformlyOn (fun j z => F a (ns j) (angleExp z))
      (fun z => rightF b (angleExp z)) atTop {z : ℂ | 0 < z.im} :=
  (rightF_locallyUniform a b C ha hb ns hlim).comp _ upper_exp_maps
    angleExp_differentiable.continuous.continuousOn

theorem rightP_halfplane_locallyUniform (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    TendstoLocallyUniformlyOn (fun j z => P a (ns j) (angleExp z))
      (fun z => rightP b (angleExp z)) atTop {z : ℂ | z.im < 0} :=
  (rightP_locallyUniform a b C ha hb ns hlim).comp _ lower_exp_maps
    angleExp_differentiable.continuous.continuousOn

theorem upper_graph_abel_bound (a : ℕ → ℂ) (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (n : ℕ) (z : ℂ) (hz : infDist z.re A < z.im) :
    ‖F a n (angleExp z)‖ ≤ 4*M := by
  have ht : 0 < z.im := (infDist_nonneg).trans_lt hz
  have ha := actual_abel a A hA hne M h n z.re z.im ht
  have hf := (le_max_left _ _).trans ha
  have hbound := Ransford.abel_graph_bound M (infDist z.re A) z.im _ hM ht hz.le hf
  rwa [← angleExp_radial, mul_comm Complex.I, Complex.re_add_im] at hbound

theorem lower_graph_abel_bound (a : ℕ → ℂ) (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (n : ℕ) (z : ℂ) (hz : z.im < -infDist z.re A) :
    ‖P a n (angleExp z)‖ ≤ 4*M := by
  have ht : 0 < -z.im := by linarith [infDist_nonneg (x := z.re) (s := A)]
  have hdz : infDist z.re A ≤ -z.im := by linarith
  have ha := actual_abel a A hA hne M h n z.re (-z.im) ht
  have hp := (le_max_right _ _).trans ha
  have hbound := Ransford.abel_graph_bound M (infDist z.re A) (-z.im) _ hM ht hdz hp
  rwa [neg_neg, ← angleExp_radial, mul_comm Complex.I, Complex.re_add_im] at hbound

end Ransford.Analytic

#print axioms Ransford.Analytic.angleExp_norm
#print axioms Ransford.Analytic.angleExp_radial
#print axioms Ransford.Analytic.radial_exp_mul
#print axioms Ransford.Analytic.radial_exterior_inv
#print axioms Ransford.Analytic.actual_abel
#print axioms Ransford.Analytic.upper_exp_maps
#print axioms Ransford.Analytic.lower_exp_maps
#print axioms Ransford.Analytic.angleExp_differentiable
#print axioms Ransford.Analytic.F_halfplane_hol
#print axioms Ransford.Analytic.P_halfplane_hol
#print axioms Ransford.Analytic.rightF_halfplane_hol
#print axioms Ransford.Analytic.rightP_halfplane_hol
#print axioms Ransford.Analytic.rightF_halfplane_locallyUniform
#print axioms Ransford.Analytic.rightP_halfplane_locallyUniform
#print axioms Ransford.Analytic.upper_graph_abel_bound
#print axioms Ransford.Analytic.lower_graph_abel_bound
