import RansfordRevisedPF

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000

/-- A smooth circle test has summable Fourier coefficients weighted by |k|.
One integration by parts converts the weighted coefficients to coefficients
of its derivative, to which the manuscript's C² estimate applies. -/
theorem smooth_first_moment (φ : Test) (hφ : SmoothTest φ) :
    Summable (fun k : ℤ => |(k : ℝ)| * ‖AddCircle.fourierCoeff φ k‖) := by
  let f : ℝ → ℂ := fun x => φ (x : Ransford.Support.Angle)
  have hf : ContDiff ℝ ∞ f := hφ
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (n := ∞) (by simpa using hf)
  have hdd : ContDiff ℝ ∞ (deriv (deriv f)) := ContDiff.deriv' (n := ∞) (by simpa using hd)
  have hddd : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := ContDiff.deriv' (n := ∞) (by simpa using hdd)
  have hper (x : ℝ) : f (x+2*Real.pi) = f x := by simp [f]
  have hdp (x : ℝ) : deriv f (x+2*Real.pi) = deriv f x := by
    have he : (fun x : ℝ => f (x+2*Real.pi)) = f := funext hper
    have hh := deriv_comp_add_const f (2*Real.pi) (x := x)
    rw [he] at hh
    exact hh.symm
  have hddp (x : ℝ) : deriv (deriv f) (x+2*Real.pi) = deriv (deriv f) x := by
    have he : (fun x : ℝ => deriv f (x+2*Real.pi)) = deriv f := funext hdp
    have hh := deriv_comp_add_const (deriv f) (2*Real.pi) (x := x)
    rw [he] at hh
    exact hh.symm
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2*Real.pi))).exists_bound_of_continuousOn hddd.continuous.continuousOn
  have hsum := RansfordFourier.periodicCoeff_summable (deriv f)
    (deriv (deriv f)) (deriv (deriv (deriv f))) C
    (fun x => (hd.differentiable (by norm_num) x).hasDerivAt)
    (fun x => (hdd.differentiable (by norm_num) x).hasDerivAt)
    hddd.continuous (by simpa using hdp 0) (by simpa using hddp 0) hC
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) _ hsum
  intro k
  by_cases hk : k = 0
  · simp [hk]
  rw [← RansfordFourier.periodicCoeff_eq_circle φ]
  change |(k : ℝ)| * ‖RansfordFourier.periodicCoeff f k‖ ≤ _
  rw [RansfordFourier.periodicCoeff_deriv f (deriv f) k hk
    (fun x => (hf.differentiable (by norm_num) x).hasDerivAt) hd.continuous (by simpa using hper 0)]
  simp only [norm_mul,norm_inv,Complex.norm_I,one_mul,Complex.norm_intCast]
  have hk' : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
  rw [← mul_assoc, mul_inv_cancel₀ hk', one_mul]

/-- The elementary convolution step behind the zero-increment
special case of the complex Tauberian criterion. -/
theorem convolution_difference (q w : ℤ → ℂ) (M : ℝ)
    (hw : Summable (fun k => ‖w k‖))
    (hm : Summable (fun k : ℤ => |(k : ℝ)| * ‖w k‖))
    (hmass : ∑' k, w k = 1)
    (hbound : ∀ n : ℕ, ∀ k : ℤ, ‖q ((n : ℤ)-k)-q (n : ℤ)‖ ≤ M * |(k : ℝ)|)
    (n : ℕ) :
    (∑' k : ℤ, (q ((n : ℤ)-k)-q (n : ℤ))*w k) =
      (∑' k : ℤ, q ((n : ℤ)-k)*w k) - q (n : ℤ) := by
  have hb : ∀ k : ℤ, ‖(q ((n : ℤ)-k)-q (n : ℤ))*w k‖ ≤ M * (|(k : ℝ)| * ‖w k‖) := by
    intro k
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound n k) (norm_nonneg _)
  have hd : Summable (fun k : ℤ => (q ((n : ℤ)-k)-q (n : ℤ))*w k) :=
    (hm.mul_left M).of_norm_bounded hb
  have hc : Summable (fun k => q (n : ℤ)*w k) := hw.of_norm.mul_left _
  have hs : Summable (fun k => q ((n : ℤ)-k)*w k) := (hd.add hc).congr (fun k => by
    change (q ((n : ℤ)-k)-q (n : ℤ))*w k + q (n : ℤ)*w k = _
    ring)
  have he : (fun k : ℤ => (q ((n : ℤ)-k)-q (n : ℤ))*w k) =
      fun k => q ((n : ℤ)-k)*w k - q (n : ℤ)*w k := funext (fun k => by ring)
  rw [he,hs.tsum_sub hc,tsum_mul_left,hmass,mul_one]

theorem convolution_tauberian_decay (q w : ℤ → ℂ) (M : ℝ)
    (hw : Summable (fun k => ‖w k‖))
    (hm : Summable (fun k : ℤ => |(k : ℝ)| * ‖w k‖))
    (hmass : ∑' k, w k = 1)
    (hbound : ∀ n : ℕ, ∀ k : ℤ, ‖q ((n : ℤ)-k)-q (n : ℤ)‖ ≤ M * |(k : ℝ)|)
    (hdiff : ∀ k : ℤ, Tendsto (fun n : ℕ => q ((n : ℤ)-k)-q (n : ℤ)) atTop (𝓝 0))
    (hloc : Tendsto (fun n : ℕ => ∑' k : ℤ, q ((n : ℤ)-k)*w k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => q (n : ℤ)) atTop (𝓝 0) := by
  have hD : Tendsto (fun n : ℕ => ∑' k : ℤ, (q ((n : ℤ)-k)-q (n : ℤ))*w k)
      atTop (𝓝 (0 : ℂ)) := by
    have h : Tendsto (fun n : ℕ => ∑' k : ℤ, (q ((n : ℤ)-k)-q (n : ℤ))*w k)
        atTop (𝓝 (∑' _ : ℤ, (0 : ℂ))) := by
      apply tendsto_tsum_of_dominated_convergence (bound := fun k : ℤ => M * (|(k : ℝ)| * ‖w k‖)) (hm.mul_left M)
      · intro k
        simpa using (hdiff k).mul_const (w k)
      · exact Eventually.of_forall fun n k => by
          rw [norm_mul,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hbound n k) (norm_nonneg _)
    simpa using h
  simp_rw [convolution_difference q w M hw hm hmass hbound] at hD
  have h := hloc.sub hD
  simpa using h

/-- The bounded-increment variant, used for the local pseudomeasure criterion. -/
theorem convolution_tauberian_bound (q w : ℤ → ℂ) (M B : ℝ)
    (hw : Summable (fun k => ‖w k‖))
    (hm : Summable (fun k : ℤ => |(k : ℝ)| * ‖w k‖))
    (hmass : ∑' k, w k = 1)
    (hbound : ∀ n : ℕ, ∀ k : ℤ, ‖q ((n : ℤ)-k)-q (n : ℤ)‖ ≤ M * |(k : ℝ)|)
    (hloc : ∀ n : ℕ, ‖∑' k : ℤ, q ((n : ℤ)-k)*w k‖ ≤ B) :
    ∀ n : ℕ, ‖q (n : ℤ)‖ ≤ B + M * (∑' k : ℤ, |(k : ℝ)| * ‖w k‖) := by
  intro n
  let d : ℤ → ℂ := fun k => (q ((n : ℤ)-k)-q (n : ℤ))*w k
  have hb (k : ℤ) : ‖d k‖ ≤ M * (|(k : ℝ)| * ‖w k‖) := by
    change ‖(q ((n : ℤ)-k)-q (n : ℤ))*w k‖ ≤ _
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound n k) (norm_nonneg _)
  have hsum : Summable (fun k => ‖d k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hm.mul_left M)
  have hD : ‖∑' k, d k‖ ≤ M * (∑' k : ℤ, |(k : ℝ)| * ‖w k‖) := by
    apply (norm_tsum_le_tsum_norm hsum).trans
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hb (hm.mul_left M)
  have hd : (∑' k, d k) = (∑' k, q ((n : ℤ)-k)*w k) - q (n : ℤ) :=
    convolution_difference q w M hw hm hmass hbound n
  have he : q (n : ℤ) = (∑' k, q ((n : ℤ)-k)*w k) - ∑' k, d k := by rw [hd]; ring
  calc
    ‖q (n : ℤ)‖ = ‖(∑' k, q ((n : ℤ)-k)*w k) - ∑' k, d k‖ := congrArg norm he
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hloc n) hD)

/-- Radial convergence of linearly growing coefficients against smooth tests. -/
theorem radialPair_limit_linear (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ k : ℤ, ‖extendCoeffs a k‖ ≤ C * (1+|(k : ℝ)|))
    (φ : Test) (hφ : SmoothTest φ) :
    Tendsto (fun t : ℝ => pairing (radialCoeffs a t) φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (pairing (extendCoeffs a) φ)) := by
  let w := fun k : ℤ => AddCircle.fourierCoeff φ (-k)
  have hs₀ : Summable (fun k => ‖w k‖) := test_summable φ
  have hs₁ : Summable (fun k : ℤ => |(k : ℝ)| * ‖w k‖) := by
    simpa [w,Function.comp_def,Int.cast_neg,abs_neg] using
      (smooth_first_moment φ hφ).comp_injective neg_injective
  have hsum : Summable (fun k : ℤ => C * (1+|(k : ℝ)|) * ‖w k‖) := by
    have he (k : ℤ) : C * (1+|(k : ℝ)|) * ‖w k‖ =
        C * (‖w k‖ + |(k : ℝ)| * ‖w k‖) := by ring
    simp_rw [he]
    exact (hs₀.add hs₁).mul_left C
  unfold pairing RansfordFourier.circlePair RansfordFourier.coeffPair
  apply tendsto_tsum_of_dominated_convergence (bound := fun k : ℤ => C * (1+|(k : ℝ)|) * ‖w k‖) hsum
  · intro k
    have hc : ContinuousAt (fun t : ℝ => radialCoeffs a t k * w k) 0 := by
      unfold radialCoeffs
      fun_prop
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [radialCoeffs,w] using hlim
  · filter_upwards [self_mem_nhdsWithin (α := ℝ) (s := Ioi (0 : ℝ))] with t ht k
    have hw : Real.exp (-t * (k.natAbs : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs, mem_Ioi.mp ht])
    change ‖radialCoeffs a t k * w k‖ ≤ _
    rw [radialCoeffs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg (extendCoeffs a k))).trans (by simpa using ha k))
      (norm_nonneg _)

theorem local_pf_linear_decay (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ k : ℤ, ‖extendCoeffs a k‖ ≤ C * (1+|(k : ℝ)|))
    (V : Set Ransford.Support.Angle) (h : LocalPFBoundary a V) (φ : Test)
    (hφ : SmoothTest φ) (hsub : tsupport φ ⊆ V) :
    Tendsto (mulDist (extendCoeffs a) φ) cofinite (𝓝 0) := by
  obtain ⟨g,hg,hdec⟩ := h
  have he (s : ℤ) : g (testMul (testMonomial (-s)) φ) =
      pairing (extendCoeffs a) (testMul (testMonomial (-s)) φ) := by
    have hsm := smoothTest_mul _ _ (smoothTest_monomial (-s)) hφ
    have hlim := hg _ hsm
      ((tsupport_mul_subset_right (f := testMonomial (-s)) (g := φ)).trans hsub)
    exact tendsto_nhds_unique hlim (radialPair_limit_linear a C ha _ hsm)
  have hzero := hdec φ hφ hsub
  simp_rw [he] at hzero
  exact hzero

/-- Local pseudomeasure version of the same radial boundary condition. -/
def LocalPMBoundary (a : ℕ → ℂ) (V : Set Ransford.Support.Angle) : Prop :=
  ∃ g : Test → ℂ,
    (∀ φ : Test, SmoothTest φ → tsupport φ ⊆ V →
      Tendsto (fun t : ℝ => pairing (radialCoeffs a t) φ) (𝓝[>] (0 : ℝ)) (𝓝 (g φ))) ∧
    (∀ φ : Test, SmoothTest φ → tsupport φ ⊆ V →
      ∃ M : ℝ, ∀ n : ℤ, ‖g (testMul (testMonomial (-n)) φ)‖ ≤ M)

theorem local_pm_linear_bound (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ k : ℤ, ‖extendCoeffs a k‖ ≤ C * (1+|(k : ℝ)|))
    (V : Set Ransford.Support.Angle) (h : LocalPMBoundary a V) (φ : Test)
    (hφ : SmoothTest φ) (hsub : tsupport φ ⊆ V) :
    ∃ M : ℝ, ∀ s : ℤ, ‖mulDist (extendCoeffs a) φ s‖ ≤ M := by
  obtain ⟨g,hg,hbd⟩ := h
  obtain ⟨M,hM⟩ := hbd φ hφ hsub
  refine ⟨M,fun s => ?_⟩
  have hsm := smoothTest_mul _ _ (smoothTest_monomial (-s)) hφ
  have hlim := hg _ hsm
    ((tsupport_mul_subset_right (f := testMonomial (-s)) (g := φ)).trans hsub)
  have he := tendsto_nhds_unique hlim (radialPair_limit_linear a C ha _ hsm)
  rw [mulDist,← he]
  exact hM s

/-- Local-PF discrete Tauberian step at the angle zero. The explicit
increment hypotheses are proved separately for the quotient coefficients. -/
theorem local_pf_tauberian_increment (q : ℕ → ℂ) (C M : ℝ)
    (hq : ∀ k : ℤ, ‖extendCoeffs q k‖ ≤ C * (1+|(k : ℝ)|))
    (hbound : ∀ n : ℕ, ∀ k : ℤ, ‖extendCoeffs q ((n : ℤ)-k)-extendCoeffs q (n : ℤ)‖ ≤ M*|(k : ℝ)|)
    (hdiff : ∀ k : ℤ, Tendsto (fun n : ℕ => extendCoeffs q ((n : ℤ)-k)-extendCoeffs q (n : ℤ)) atTop (𝓝 0))
    (V : Set Ransford.Support.Angle) (hV : IsOpen V) (h0 : (0 : Ransford.Support.Angle) ∈ V)
    (hpf : LocalPFBoundary q V) : Tendsto q atTop (𝓝 0) := by
  obtain ⟨χ,hχ,hs,W,hW,h0W,hone⟩ := smooth_local_cutoff V hV 0 h0
  let w : ℤ → ℂ := AddCircle.fourierCoeff χ
  have hmass : ∑' k, w k = 1 := by
    have he := Fourier_recover χ 0
    simpa [w,hone 0 h0W] using he
  have hdec := local_pf_linear_decay q C hq V hpf χ hχ hs
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hnat : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite :=
    hi.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop])
  have hloc : Tendsto (fun n : ℕ => ∑' k : ℤ, extendCoeffs q ((n : ℤ)-k)*w k) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mulDist_conv,w] using hdec.comp hnat
  have h := convolution_tauberian_decay (extendCoeffs q) w M (coef_summable χ)
    (smooth_first_moment χ hχ) hmass hbound hdiff hloc
  simpa [extendCoeffs] using h

theorem local_pm_tauberian_increment (q : ℕ → ℂ) (C M : ℝ)
    (hq : ∀ k : ℤ, ‖extendCoeffs q k‖ ≤ C * (1+|(k : ℝ)|))
    (hbound : ∀ n : ℕ, ∀ k : ℤ, ‖extendCoeffs q ((n : ℤ)-k)-extendCoeffs q (n : ℤ)‖ ≤ M*|(k : ℝ)|)
    (V : Set Ransford.Support.Angle) (hV : IsOpen V) (h0 : (0 : Ransford.Support.Angle) ∈ V)
    (hpm : LocalPMBoundary q V) : ∃ D : ℝ, ∀ n, ‖q n‖ ≤ D := by
  obtain ⟨χ,hχ,hs,W,hW,h0W,hone⟩ := smooth_local_cutoff V hV 0 h0
  let w : ℤ → ℂ := AddCircle.fourierCoeff χ
  have hmass : ∑' k, w k = 1 := by
    have he := Fourier_recover χ 0
    simpa [w,hone 0 h0W] using he
  obtain ⟨B,hB⟩ := local_pm_linear_bound q C hq V hpm χ hχ hs
  have hloc (n : ℕ) : ‖∑' k : ℤ, extendCoeffs q ((n : ℤ)-k)*w k‖ ≤ B := by
    simpa only [mulDist_conv,w] using hB (n : ℤ)
  refine ⟨B + M * (∑' k : ℤ, |(k : ℝ)| * ‖w k‖),?_⟩
  intro n
  have h := convolution_tauberian_bound (extendCoeffs q) w M B (coef_summable χ)
    (smooth_first_moment χ hχ) hmass hbound hloc n
  simpa [extendCoeffs] using h

end Ransford.Manuscript
#print axioms Ransford.Manuscript.smooth_first_moment
#print axioms Ransford.Manuscript.convolution_tauberian_decay
#print axioms Ransford.Manuscript.convolution_tauberian_bound
#print axioms Ransford.Manuscript.radialPair_limit_linear
#print axioms Ransford.Manuscript.local_pf_tauberian_increment
#print axioms Ransford.Manuscript.local_pm_tauberian_increment
