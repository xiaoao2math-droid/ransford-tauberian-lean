import RansfordManuscriptArticle

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 300000

/-- The original C² test type with the additional C∞ property. -/
def SmoothTest (φ : Test) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ => φ (x : Ransford.Support.Angle))

theorem smoothTest_monomial (k : ℤ) : SmoothTest (testMonomial k) := by
  unfold SmoothTest
  change ContDiff ℝ ∞ (fun t : ℝ => AddCircle.fourier k (t : Ransford.Support.Angle))
  simp_rw [AddCircle.fourier_coe_apply]
  have hreal : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem smoothTest_one : SmoothTest testOne := contDiff_const

theorem smoothTest_mul (φ ψ : Test) (hφ : SmoothTest φ) (hψ : SmoothTest ψ) :
    SmoothTest (testMul φ ψ) := hφ.mul hψ

theorem smoothTest_bump (x : Ransford.Support.Angle) (r : ℝ) (hr : 0 < r) :
    SmoothTest (bumpTest x r hr) := by
  unfold SmoothTest
  change ContDiff ℝ ∞ (fun t : ℝ => ((circleBump x r hr) (unitChar (t : Ransford.Support.Angle)) : ℂ))
  apply Complex.ofRealCLM.contDiff.comp
  exact (circleBump x r hr).contDiff.comp (smoothTest_monomial 1)

/-- Radial Fourier sequence at radius exp(-t). -/
def radialCoeffs (a : ℕ → ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  (Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * extendCoeffs a k

theorem radialCoeffs_pos (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    radialCoeffs a t (n : ℤ) = (Real.exp (-t) : ℂ)^n * a n := by
  simp only [radialCoeffs, extendCoeffs, Int.natAbs_natCast, Int.natCast_nonneg,
    ite_eq_left, Int.toNat_natCast, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
  rw [show -t * (n : ℝ) = (n : ℝ) * (-t) by ring]

theorem radialCoeffs_neg (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    radialCoeffs a t (-(n : ℤ)-1) = 0 := by
  have hn : ¬ (0 : ℤ) ≤ -(n : ℤ)-1 := by omega
  unfold radialCoeffs extendCoeffs
  rw [ite_eq_right hn,mul_zero]

/-- The damped coefficients are summable for every positive radial parameter,
without assuming bounded Taylor coefficients. -/
theorem radialCoeffs_norm_summable (a : ℕ → ℂ) (ha : TaylorInside a)
    (t : ℝ) (ht : 0 < t) : Summable (fun k => ‖radialCoeffs a t k‖) := by
  apply Summable.of_nat_of_neg_add_one
  · have he (n : ℕ) : ‖radialCoeffs a t (n : ℤ)‖ = ‖a n‖ * Real.exp (-t)^n := by
      rw [radialCoeffs_pos,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),mul_comm]
    simp_rw [he]
    exact ha _ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  · have he (n : ℕ) : ‖radialCoeffs a t (-((n : ℤ)+1))‖ = 0 := by
      rw [show -((n : ℤ)+1) = -(n : ℤ)-1 by omega,radialCoeffs_neg,norm_zero]
    simp_rw [he]
    exact summable_zero

theorem radialSeries_actual (a : ℕ → ℂ) (ha : TaylorInside a)
    (t : ℝ) (ht : 0 < t) (x : Ransford.Support.Angle) :
    (∑' k : ℤ, radialCoeffs a t k * AddCircle.fourier k x) =
      F a 0 (radialCircle t x) := by
  let u : ℤ → ℂ := fun k => radialCoeffs a t k * AddCircle.fourier k x
  have hu : Summable u := by
    apply (radialCoeffs_norm_summable a ha t ht).of_norm_bounded
    intro k
    change ‖radialCoeffs a t k * AddCircle.fourier k x‖ ≤ ‖radialCoeffs a t k‖
    rw [norm_mul, show ‖AddCircle.fourier k x‖ = 1 from Circle.norm_coe _, mul_one]
  change (∑' k, u k) = _
  rw [tsum_of_nat_of_neg_add_one (hu.comp_injective Nat.cast_injective)
    (hu.comp_injective (fun i j h => by omega))]
  have hzero (n : ℕ) : u (-((n : ℤ)+1)) = 0 := by
    change radialCoeffs a t (-((n : ℤ)+1)) * AddCircle.fourier _ x = 0
    rw [show -((n : ℤ)+1) = -(n : ℤ)-1 by omega, radialCoeffs_neg, zero_mul]
  simp_rw [hzero]
  rw [tsum_zero,add_zero]
  unfold F
  apply tsum_congr
  intro n
  change radialCoeffs a t (n : ℤ) * AddCircle.fourier (n : ℤ) x = a (0+n) * radialCircle t x ^ n
  rw [radialCoeffs_pos, RansfordFourier.fourier_pos_nat, radialCircle, mul_pow, zero_add]
  ring

/-- Pairing the radial sequence is exactly integration of the original analytic
function on the circle of radius exp(-t), including the unbounded-coefficient case. -/
theorem radialPair_actual (a : ℕ → ℂ) (ha : TaylorInside a)
    (t : ℝ) (ht : 0 < t) (φ : Test) :
    pairing (radialCoeffs a t) φ =
      ∫ x : Ransford.Support.Angle, F a 0 (radialCircle t x) * φ x ∂AddCircle.haarAddCircle := by
  unfold pairing
  rw [RansfordFourier.circlePair_integral_series (T := 2*Real.pi) (radialCoeffs a t) (φ : Ransford.Support.Angle → ℂ) (radialCoeffs_norm_summable a ha t ht) φ.cont]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [radialSeries_actual a ha t ht x]

/-- Local pseudofunction boundary data tested on actual C∞ local tests.
The local distribution is represented by its values g on those tests;
distributional continuity is not needed by the implication proved here. -/
def LocalPFBoundary (a : ℕ → ℂ) (V : Set Ransford.Support.Angle) : Prop :=
  ∃ g : Test → ℂ,
    (∀ φ : Test, SmoothTest φ → tsupport φ ⊆ V →
      Tendsto (fun t : ℝ => pairing (radialCoeffs a t) φ) (𝓝[>] (0 : ℝ)) (𝓝 (g φ))) ∧
    (∀ φ : Test, SmoothTest φ → tsupport φ ⊆ V →
      Tendsto (fun n : ℤ => g (testMul (testMonomial (-n)) φ)) cofinite (𝓝 0))

theorem radialPair_limit (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (φ : Test) :
    Tendsto (fun t : ℝ => pairing (radialCoeffs a t) φ) (𝓝[>] (0 : ℝ))
      (𝓝 (pairing (extendCoeffs a) φ)) :=
  RansfordFourier.coeffPair_poisson_limit (extendCoeffs a)
    (fun k => AddCircle.fourierCoeff φ (-k)) C (extend_bound a C ha) (test_summable φ)

theorem global_pf_forces_decay (a : ℕ → ℂ)
    (h : LocalPFBoundary a (Set.univ : Set Ransford.Support.Angle)) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨g,hg,hdec⟩ := h
  have hgmono (n : ℤ) : g (testMul (testMonomial (-n)) testOne) = extendCoeffs a n := by
    have he : testMul (testMonomial (-n)) testOne = testMonomial (-n) :=
      DFunLike.ext _ _ fun x => by simp
    rw [he]
    have hlim := hg (testMonomial (-n)) (smoothTest_monomial _) (subset_univ _)
    have hlim' : Tendsto (fun t : ℝ => pairing (radialCoeffs a t) (testMonomial (-n)))
        (𝓝[>] (0 : ℝ)) (𝓝 (extendCoeffs a n)) := by
      simp_rw [pairing_monomial, radialCoeffs]
      have hc : ContinuousAt (fun t : ℝ => (Real.exp (-t * (n.natAbs : ℝ)) : ℂ) * extendCoeffs a n) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact tendsto_nhds_unique hlim hlim'
  have hzero := hdec testOne smoothTest_one (subset_univ _)
  simp_rw [hgmono] at hzero
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hnat : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite :=
    hi.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop])
  simpa [Function.comp_def,extendCoeffs] using hzero.comp hnat

/-- Locality of the C∞ test definition, for bounded coefficients. -/
theorem local_pf_localized_decay (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C)
    (V : Set Ransford.Support.Angle) (h : LocalPFBoundary a V) (φ : Test)
    (hφ : SmoothTest φ) (hsub : tsupport φ ⊆ V) :
    Tendsto (mulDist (extendCoeffs a) φ) cofinite (𝓝 0) := by
  obtain ⟨g,hg,hdec⟩ := h
  have he (s : ℤ) : g (testMul (testMonomial (-s)) φ) =
      pairing (extendCoeffs a) (testMul (testMonomial (-s)) φ) := by
    have hlim := hg _ (smoothTest_mul _ _ (smoothTest_monomial _) hφ)
      ((tsupport_mul_subset_right (f := testMonomial (-s)) (g := φ)).trans hsub)
    exact tendsto_nhds_unique hlim (radialPair_limit a C ha _)
  have hzero := hdec φ hφ hsub
  simp_rw [he] at hzero
  exact hzero

/-- Modulated Fourier pairing limit on a test, from the manuscript's
distributional right-limit convergence. -/
theorem right_limit_localized_zero (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (V : Set Ransford.Support.Angle) (hpf : LocalPFBoundary a V) (φ : Test)
    (hφ : SmoothTest φ) (hsub : tsupport φ ⊆ V) : pairing b φ = 0 := by
  have h₁ := RansfordFourier.coeffPair_right_limit (extendCoeffs a) b
    (fun k => AddCircle.fourierCoeff φ (-k)) ns C (extend_bound a C ha) hlim (test_summable φ)
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have hnat : Tendsto (fun n : ℕ => (n : ℤ)) atTop cofinite :=
    hi.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop])
  have h₂ := (local_pf_localized_decay a C ha V hpf φ hφ hsub).comp (hnat.comp hns)
  have he (j : ℕ) :
      RansfordFourier.coeffPair (fun k => extendCoeffs a ((ns j : ℤ)+k))
        (fun k => AddCircle.fourierCoeff φ (-k)) = mulDist (extendCoeffs a) φ (ns j : ℤ) := by
    change RansfordFourier.circlePair (fun k => extendCoeffs a ((ns j : ℤ)+k)) φ =
      RansfordFourier.circlePair (extendCoeffs a) (testMul (testMonomial (-(ns j : ℤ))) φ)
    rw [show (fun k => extendCoeffs a ((ns j : ℤ)+k)) =
      (fun k => extendCoeffs a (k+(ns j : ℤ))) from funext fun k => by rw [add_comm]]
    exact RansfordFourier.circlePair_modulate _ _ _
  simp_rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

/-- The bounded distribution product is associative with smooth cutoffs.
Absolute convergence permits exactly the rearrangement of its two Fourier sums. -/
theorem pairing_mulDist_assoc (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (χ φ : Test) : pairing b (testMul χ φ) = pairing (mulDist b χ) φ := by
  let u : ℤ → ℂ := AddCircle.fourierCoeff χ
  let v : ℤ → ℂ := AddCircle.fourierCoeff φ
  let F : ℤ × ℤ → ℂ := fun p => b p.1 * (u p.2 * v (-p.1-p.2))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2,-p.1-p.2)
      invFun := fun p => (-p.2-p.1,p.1)
      left_inv := by
        rintro ⟨k,j⟩
        apply Prod.ext
        · change -(-k-j)-j = k
          omega
        · rfl
      right_inv := by
        rintro ⟨k,j⟩
        apply Prod.ext
        · rfl
        · change -(-j-k)-k = j
          omega }
  have hC : 0 ≤ C := (norm_nonneg (b 0)).trans (hb 0)
  have hu : Summable (fun k => ‖u k‖) := coef_summable χ
  have hv : Summable (fun k => ‖v k‖) := coef_summable φ
  let q : ℤ × ℤ → ℝ := fun p => C * ‖u p.1‖ * ‖v p.2‖
  have hq0 : 0 ≤ q := fun p => mul_nonneg (mul_nonneg hC (norm_nonneg (u p.1))) (norm_nonneg (v p.2))
  have hbase : Summable q := by
    apply (summable_prod_of_nonneg (f := q) hq0).mpr
    constructor
    · intro k
      change Summable (fun j : ℤ => (C * ‖u k‖) * ‖v j‖)
      exact hv.mul_left (C * ‖u k‖)
    · change Summable (fun k : ℤ => ∑' j : ℤ, (C * ‖u k‖) * ‖v j‖)
      simp_rw [tsum_mul_left]
      exact (hu.mul_left C).mul_right (∑' j, ‖v j‖)
  have hnorm : Summable (fun p => ‖F p‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hbase.comp_injective e.injective)
    intro p
    simp only [F, norm_mul, Function.comp_apply]
    change ‖b p.1‖ * (‖u p.2‖ * ‖v (-p.1-p.2)‖) ≤ C * ‖u p.2‖ * ‖v (-p.1-p.2)‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hF : Summable F := hnorm.of_norm
  let e' : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1-p.2,p.2)
      invFun := fun p => (p.1+p.2,p.2)
      left_inv := by
        rintro ⟨k,j⟩
        apply Prod.ext
        · change k-j+j = k
          omega
        · rfl
      right_inv := by
        rintro ⟨k,j⟩
        apply Prod.ext
        · change k+j-j = k
          omega
        · rfl }
  have hF' : Summable (F ∘ e') := hF.comp_injective e'.injective
  calc
    pairing b (testMul χ φ) = ∑' k : ℤ, b k * (∑' j : ℤ, u j * v (-k-j)) := by
      change (∑' k : ℤ, b k * AddCircle.fourierCoeff (testMul χ φ) (-k)) = _
      simp only [coef_mul, u, v]
    _ = ∑' p : ℤ × ℤ, F p := by
      rw [hF.tsum_prod]
      apply tsum_congr
      intro k
      rw [← tsum_mul_left]
    _ = ∑' p : ℤ × ℤ, (F ∘ e') p := (e'.tsum_eq F).symm
    _ = pairing (mulDist b χ) φ := by
      rw [hF'.tsum_prod]
      change (∑' s : ℤ, ∑' j : ℤ, F (e' (s,j))) =
        ∑' s : ℤ, mulDist b χ s * v (-s)
      simp_rw [mulDist_conv]
      apply tsum_congr
      intro k
      rw [← tsum_mul_right]
      apply tsum_congr
      intro j
      change b (k-j) * (u j * v (-(k-j)-j)) = (b (k-j) * u j) * v (-k)
      rw [show -(k-j)-j = -k by omega, mul_assoc]

/-- A genuinely C∞ cutoff equal to one on a neighborhood. -/
theorem smooth_local_cutoff (V : Set Ransford.Support.Angle) (hV : IsOpen V) (x : Ransford.Support.Angle) (hx : x ∈ V) :
    ∃ χ : Test, SmoothTest χ ∧ tsupport χ ⊆ V ∧
      ∃ W : Set Ransford.Support.Angle, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, χ y = 1 := by
  let f : Ransford.Support.Angle → ℂ := unitChar
  have hf : Continuous f := unitChar.cont
  have hcl : IsClosed (f '' Vᶜ) := (hV.isClosed_compl.isCompact.image hf).isClosed
  have hx' : f x ∈ (f '' Vᶜ)ᶜ := by
    rintro ⟨y,hy,h⟩
    exact hy (unitChar_injective h ▸ hx)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (f x) hx'
  let χ := bumpTest x r hr
  have hs : tsupport χ ⊆ V := by
    intro y hy
    have hyb := closedBall_subset_ball (by linarith : r/2 < r) (bumpTest_support x r hr hy)
    by_contra hn
    exact (hball hyb) ⟨y,hn,rfl⟩
  let W : Set Ransford.Support.Angle := interior {y | χ y = 1}
  refine ⟨χ,smoothTest_bump x r hr,hs,W,isOpen_interior,?_,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (bumpTest_one_near x r hr)
  · intro y hy
    exact interior_subset hy

/-- Support inclusion in Lemma 2.1 follows from smooth-local right-limit
vanishing and the unchanged C² encoding of the circular support. -/
theorem right_support_subset_pf (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (E : Set Ransford.Support.Angle) (hE : IsClosed E) (hpf : LocalPFBoundary a Eᶜ) :
    support b ⊆ E := by
  intro x hx
  by_contra hxE
  obtain ⟨χ,hχ,hs,W,hW,hxW,hone⟩ := smooth_local_cutoff Eᶜ hE.isOpen_compl x hxE
  have hz (n : ℤ) : mulDist b χ n = 0 := by
    apply right_limit_localized_zero a b C ha ns hns hlim Eᶜ hpf
    · exact smoothTest_mul _ _ (smoothTest_monomial _) hχ
    · exact (tsupport_mul_subset_right (f := testMonomial (-n)) (g := χ)).trans hs
  refine ((support_local_iff b x).mpr ⟨W,hW,hxW,?_⟩) hx
  intro φ hφ
  have he : testMul χ φ = φ := DFunLike.ext _ _ fun y => by
    by_cases hy : y ∈ tsupport φ
    · rw [testMul_apply,hone y (hφ hy),one_mul]
    · rw [testMul_apply,image_eq_zero_of_notMem_tsupport hy,mul_zero]
  rw [← he, pairing_mulDist_assoc b C hb χ φ, show mulDist b χ = 0 from funext hz]
  simp [pairing,RansfordFourier.circlePair,RansfordFourier.coeffPair]

theorem lemma_2_1_revised (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (E : Set Ransford.Support.Angle) (hE : IsClosed E) (hpf : LocalPFBoundary a Eᶜ) :
    support b ⊆ E ∧ DifferentiableOn ℂ (cauchyTransform b) (ζ '' (support b))ᶜ ∧
      (∀ z (hz : ‖z‖ ≠ 1), cauchyTransform b z = pairing b (kernelTest z hz)) ∧
      (∀ z, ‖z‖ < 1 → cauchyTransform b z = rightF b z) ∧
      (∀ z, 1 < ‖z‖ → cauchyTransform b z = -rightP b z) :=
  ⟨right_support_subset_pf a b C ha hb ns hns hlim E hE hpf,
    cauchyTransform_hol b C hb,cauchyTransform_kernel b C hb,
    cauchyTransform_inside b,cauchyTransform_outside b⟩

/-- Revised main theorem: the same empty-set and Baire proof in the latest TeX,
with local pseudofunction data replacing analytic continuation. -/
theorem theorem_1_1_revised (a : ℕ → ℂ) (E : Set Ransford.Support.Angle) (hE : IsClosed E)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) : Tendsto a atTop (𝓝 0) := by
  by_cases hE0 : E = ∅
  · exact global_pf_forces_decay a (by simpa [hE0] using hpf)
  · obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp hE0
    obtain ⟨M,hM⟩ := hbounded x hx
    let C := 2*M
    have ha : ∀ k, ‖a k‖ ≤ C := Ransford.coefficient_bound a _ (char_norm x) M hM
    by_contra hn
    rw [Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨ε,hε,hfreq⟩ := hn
    have hfreq' : ∃ᶠ n : ℕ in atTop, ε ≤ ‖extendCoeffs a (n : ℤ)‖ := by
      apply hfreq.mono
      intro n hn'
      simpa [extendCoeffs, dist_zero_right] using hn'
    obtain ⟨b,hb,_,hb₀,ns,hns,hlim⟩ :=
      Ransford.nonzero_right_limit (extendCoeffs a) C ε (extend_bound a C ha) hε hfreq'
    have hnt : Tendsto ns atTop atTop := hns.tendsto_atTop
    have hKne := support_nonempty b C hb 0 hb₀
    have hKE : support b ⊆ E := (lemma_2_1_revised a b C ha hb ns hnt hlim E hE hpf).1
    let K := support b
    let : Nonempty K := hKne.to_subtype
    let : CompleteSpace K := (support_closed b).isComplete.completeSpace_coe
    let f := fun n (u : K) => Ransford.partialSum a n (ζ u)
    have hfc (n : ℕ) : Continuous (f n) := by
      unfold f Ransford.partialSum
      have hζ : Continuous (fun u : K => ζ u) := unitChar.cont.comp continuous_subtypeVal
      fun_prop
    exact Ransford.baire_contradiction f hfc (fun u => hbounded u (hKE u.2))
      (level_interior_empty a b C ha hb ns hnt hlim)

theorem global_pf_of_decay (a : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 0)) :
    LocalPFBoundary a (Set.univ : Set Ransford.Support.Angle) := by
  have hzero := extended_coeff_decay a ha
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto_cofinite hzero).exists_norm_le
  have hb (k : ℤ) : ‖extendCoeffs a k‖ ≤ C := hC _ ⟨k,rfl⟩
  have ha' (n : ℕ) : ‖a n‖ ≤ C := by simpa [extendCoeffs] using hb (n : ℤ)
  refine ⟨pairing (extendCoeffs a),fun φ _ _ => radialPair_limit a C ha' φ,?_⟩
  intro φ _ _
  exact mulDist_decay _ C hb hzero φ

theorem global_pf_iff_decay (a : ℕ → ℂ) :
    LocalPFBoundary a (Set.univ : Set Ransford.Support.Angle) ↔ Tendsto a atTop (𝓝 0) :=
  ⟨global_pf_forces_decay a, global_pf_of_decay a⟩

theorem theorem_1_1_revised_inclusive (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (_ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) : Tendsto a atTop (𝓝 0) :=
  theorem_1_1_revised a E hE (fun x hx => (inclusive_bound_equivalence a _).mp (hbounded x hx)) hpf

/-- Both equivalent conclusions of revised Theorem 1.1. -/
theorem theorem_1_1_revised_full (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) :
    Tendsto a atTop (𝓝 0) ∧ LocalPFBoundary a Set.univ := by
  have hz := theorem_1_1_revised_inclusive a E hE ha hbounded hpf
  exact ⟨hz, global_pf_of_decay a hz⟩

end Ransford.Manuscript

#print axioms Ransford.Manuscript.global_pf_iff_decay
#print axioms Ransford.Manuscript.pairing_mulDist_assoc
#print axioms Ransford.Manuscript.lemma_2_1_revised
#print axioms Ransford.Manuscript.theorem_1_1_revised_inclusive
#print axioms Ransford.Manuscript.radialPair_actual
#print axioms Ransford.Manuscript.right_limit_localized_zero
#print axioms Ransford.Manuscript.theorem_1_1_revised_full
