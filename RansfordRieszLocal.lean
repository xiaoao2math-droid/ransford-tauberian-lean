import RansfordLocalElimination

open Set Filter Metric Complex Topology
open scoped Topology NNReal
namespace Ransford.Analytic
open Ransford.Shift

/-- The exact normalized Riesz estimate in horizontal interval coordinates.
K is the real lift of the right-limit support; A is its closed bounded
portion on which partial sums are uniformly bounded. -/
theorem local_riesz_bound_real (K A : Set ℝ) (_hA : IsClosed A) (_hne : A.Nonempty)
    (x₀ h M : ℝ) (_hh : 0 < h) (hM : 0 ≤ M) (hx₀ : x₀ ∈ A)
    (hlocal : ∀ u ∈ Ioo (x₀-2*h) (x₀+2*h), u ∈ K ↔ u ∈ A)
    (G : ℂ → ℂ)
    (hhol : DifferentiableOn ℂ G {z : ℂ | z.im ≠ 0 ∨ z.re ∉ K})
    (hoff : ∀ z : ℂ, z.im ≠ 0 → ‖G z‖ ≤ 2*M*(1 + infDist z.re A / |z.im|))
    (x y : ℝ) (hx : x ∈ Ioo (x₀-h) (x₀+h)) (hy : y ≠ 0) :
    ‖G ((x : ℂ) + Complex.I*(y : ℂ))‖ ≤ 16*M := by
  let d := infDist x A
  have hd : 0 ≤ d := infDist_nonneg
  have hz (v : ℝ) : (((x : ℂ) + Complex.I * (v : ℂ))).re = x ∧
      (((x : ℂ) + Complex.I * (v : ℂ))).im = v := by
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  by_cases hylarge : d/2 ≤ |y|
  · have h := hoff ((x : ℂ) + Complex.I*(y : ℂ)) (by rw [(hz y).2]; exact hy)
    rw [(hz y).1, (hz y).2] at h
    have habs : 0 < |y| := abs_pos.mpr hy
    have hdiv : d/|y| ≤ 2 := (div_le_iff₀ habs).2 (by linarith)
    exact h.trans (by dsimp [d] at hdiv ⊢; nlinarith)
  let r := d/2
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg y]
  have hd₀ : d ≤ |x-x₀| := by
    dsimp [d]
    simpa [Real.dist_eq] using infDist_le_dist_of_mem hx₀
  have hxx : |x-x₀| < h := (abs_lt).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrh : r < h/2 := by dsimp [r]; linarith
  have hrl : ∀ u : ℝ, |u-x| ≤ r → u ∉ K := by
    intro u hu hK
    have hul : x₀-2*h < u := by
      have := (abs_le.mp hu).1
      linarith [hx.1]
    have huu : u < x₀+2*h := by
      have := (abs_le.mp hu).2
      linarith [hx.2]
    have huA := (hlocal u ⟨hul,huu⟩).mp hK
    have hub := infDist_le_dist_of_mem (x := x) huA
    rw [Real.dist_eq, abs_sub_comm] at hub
    change d ≤ |u-x| at hub
    dsimp [r] at hu hr
    linarith
  let F := fun w : ℂ => G ((x : ℂ) + (r : ℂ)*w)
  have hmaps : MapsTo (fun w : ℂ => (x : ℂ) + (r : ℂ)*w)
      (closedBall 0 1) {z : ℂ | z.im ≠ 0 ∨ z.re ∉ K} := by
    intro w hw
    by_cases hwim : (((x : ℂ)+(r : ℂ)*w)).im ≠ 0
    · exact Or.inl hwim
    · apply Or.inr
      apply hrl
      have hn : ‖w‖ ≤ 1 := by simpa using hw
      have hre := (Complex.abs_re_le_norm w).trans hn
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hre
  have hF : DifferentiableOn ℂ F (closedBall 0 1) :=
    hhol.comp (by fun_prop) hmaps
  have hFb (w : ℂ) (hw : ‖w‖ = 1) (hwi : w.im ≠ 0) :
      ‖F w‖ ≤ 2*M*(1+3/|w.im|) := by
    have hp : ((x : ℂ)+(r : ℂ)*w).im = r*w.im := by
      simp [Complex.add_im, Complex.mul_im]
    have hpr : ((x : ℂ)+(r : ℂ)*w).re = x+r*w.re := by
      simp [Complex.add_re, Complex.mul_re]
    have hnon : ((x : ℂ)+(r : ℂ)*w).im ≠ 0 := by
      rw [hp]
      exact mul_ne_zero hr.ne' hwi
    have hbb := hoff _ hnon
    rw [hp, hpr, abs_mul, abs_of_pos hr] at hbb
    have hL := (Metric.lipschitz_infDist_pt A).dist_le_mul (x+r*w.re) x
    rw [Real.dist_eq, Real.dist_eq] at hL
    have hL' : infDist (x+r*w.re) A - d ≤ r * |w.re| := by
      have he : x+r*w.re-x = r*w.re := by ring
      rw [he, abs_mul, abs_of_pos hr, NNReal.coe_one, one_mul] at hL
      exact (le_abs_self _).trans hL
    have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw.le
    have hdist : infDist (x+r*w.re) A ≤ 3*r := by
      have := mul_le_of_le_one_right hr.le hre
      dsimp [r] at hL' this ⊢
      linarith
    have hpos : 0 < |w.im| := abs_pos.mpr hwi
    have hquot : infDist (x+r*w.re) A / (r*|w.im|) ≤ 3/|w.im| := by
      rw [div_le_div_iff₀ (mul_pos hr hpos) hpos]
      nlinarith [mul_le_mul_of_nonneg_right hdist hpos.le]
    exact hbb.trans (mul_le_mul_of_nonneg_left (by linarith [hquot]) (by positivity))
  have hy' : |y/r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact (not_le.mp hylarge).le
  have hR := Ransford.riesz_local_bound F M hM hF hFb (y/r) hy'
  change ‖G ((x : ℂ)+(r : ℂ)*(((y/r : ℝ) : ℂ)*Complex.I))‖ ≤ _ at hR
  have heq : (x : ℂ)+(r : ℂ)*(((y/r : ℝ) : ℂ)*Complex.I) = (x : ℂ)+Complex.I*(y : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rwa [heq] at hR

/-- The apparent inverse-height estimate passes from the Abel bounds
to the locally uniform right-limit functions and hence to any common
holomorphic continuation. -/
theorem right_off_axis_bound (a : ℕ → ℂ) (b : ℤ → ℂ) (C M : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (hpartial : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (hM : 0 ≤ M) (G : ℂ → ℂ)
    (hup : ∀ z, 0 < z.im → G z = rightF b (angleExp z))
    (hdown : ∀ z, z.im < 0 → G z = -rightP b (angleExp z))
    (z : ℂ) (hz : z.im ≠ 0) :
    ‖G z‖ ≤ 2*M*(1+infDist z.re A / |z.im|) := by
  have hreal : ((z.re : ℂ) + Complex.I*(z.im : ℂ)) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hexp : radial z.im z.re = angleExp z := by
    rw [← angleExp_radial, hreal]
  have hratio (t : ℝ) (ht : 0 < t) :
      2*M*(1+infDist z.re A/(Real.exp t-1)) ≤ 2*M*(1+infDist z.re A/t) := by
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hden : t ≤ Real.exp t-1 := by linarith [Real.add_one_le_exp t]
    gcongr; exact infDist_nonneg
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · rw [hdown z hneg, norm_neg, abs_of_neg hneg]
    have ht : 0 < -z.im := neg_pos.mpr hneg
    have h := (rightP_halfplane_locallyUniform a b C ha hb ns hlim).tendsto_at
      (show z ∈ {z : ℂ | z.im < 0} from hneg)
    apply le_of_tendsto h.norm
    apply Eventually.of_forall
    intro j
    have hA := actual_abel a A hA hne M hpartial (ns j) z.re (-z.im) ht
    have hp := (le_max_right _ _).trans hA
    rw [neg_neg, hexp] at hp
    exact hp.trans (hratio _ ht)
  · rw [hup z hpos, abs_of_pos hpos]
    have h := (rightF_halfplane_locallyUniform a b C ha hb ns hlim).tendsto_at
      (show z ∈ {z : ℂ | 0 < z.im} from hpos)
    apply le_of_tendsto h.norm
    apply Eventually.of_forall
    intro j
    have ha' := actual_abel a A hA hne M hpartial (ns j) z.re z.im hpos
    have hf := (le_max_left _ _).trans ha'
    rw [hexp] at hf
    exact hf.trans (hratio _ hpos)

end Ransford.Analytic

#print axioms Ransford.Analytic.local_riesz_bound_real

#print axioms Ransford.Analytic.right_off_axis_bound
