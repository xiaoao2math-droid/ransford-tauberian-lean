import RansfordRational

open Set Filter Complex Metric Topology
open scoped Topology
noncomputable section
namespace Ransford.Wiener
open Ransford.Support
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

def unitChar : Test := testMonomial 1
def invChar : Test := testMonomial (-1)

theorem char_mul_inv (x : Angle) : unitChar x * invChar x = 1 := by
  change AddCircle.fourier 1 x * AddCircle.fourier (-1) x = 1
  rw [← AddCircle.fourier_add]
  norm_num

theorem char_norm (x : Angle) : ‖unitChar x‖ = 1 := Circle.norm_coe _
theorem invChar_norm (x : Angle) : ‖invChar x‖ = 1 := Circle.norm_coe _

theorem unitChar_injective : Function.Injective (fun x : Angle => unitChar x) :=
  fourierOne_injective

/-- A bump smoothly pulled back from the complex-plane embedding of
the circle. The two radii will be nested to remove the Cauchy pole. -/
def circleBump (x : Angle) (r : ℝ) (hr : 0 < r) : ContDiffBump (unitChar x) :=
  ⟨r/4, r/2, by positivity, by linarith⟩

def bumpTest (x : Angle) (r : ℝ) (hr : 0 < r) : Test where
  f := fun y => ((circleBump x r hr) (unitChar y) : ℂ)
  cont := Complex.continuous_ofReal.comp ((circleBump x r hr).continuous.comp unitChar.cont)
  smooth := by
    apply Complex.ofRealCLM.contDiff.comp
    exact (circleBump x r hr).contDiff.comp unitChar.smooth

theorem bumpTest_support (x : Angle) (r : ℝ) (hr : 0 < r) :
    tsupport (bumpTest x r hr) ⊆ (fun y : Angle => unitChar y) ⁻¹' closedBall (unitChar x) (r/2) := by
  apply closure_minimal ?_ (isClosed_closedBall.preimage unitChar.cont)
  intro y hy
  apply ball_subset_closedBall
  change unitChar y ∈ ball (unitChar x) (circleBump x r hr).rOut
  rw [← (circleBump x r hr).support_eq]
  intro hz
  exact hy (by change ((circleBump x r hr) (unitChar y) : ℂ) = 0; rw [hz, Complex.ofReal_zero])

theorem bumpTest_one_near (x : Angle) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, bumpTest x r hr y = 1 := by
  have ht : Tendsto (fun y : Angle => unitChar y) (𝓝 x) (𝓝 (unitChar x)) := unitChar.cont.continuousAt
  filter_upwards [ht.eventually (circleBump x r hr).eventuallyEq_one] with y hy
  change ((circleBump x r hr) (unitChar y) : ℂ) = 1
  rw [show (circleBump x r hr) (unitChar y) = 1 from hy]
  simp

theorem bumpTest_nested (x y : Angle) (r : ℝ) (hr : 0 < r) :
    bumpTest x r hr y ≠ 1 → bumpTest x (r/4) (by positivity) y = 0 := by
  intro hn
  by_contra hy
  have hsup : y ∈ tsupport (bumpTest x (r/4) (by positivity)) := subset_tsupport _ hy
  have hclose := bumpTest_support x (r/4) (by positivity) hsup
  change dist (unitChar y) (unitChar x) ≤ (r/4)/2 at hclose
  have hclose' : unitChar y ∈ closedBall (unitChar x) (circleBump x r hr).rIn := by
    change dist (unitChar y) (unitChar x) ≤ r/4
    linarith
  apply hn
  change ((circleBump x r hr) (unitChar y) : ℂ) = 1
  rw [(circleBump x r hr).one_of_mem_closedBall hclose']
  simp

theorem exists_bump_pair (b : ℤ → ℂ) (x : Angle) (hx : x ∉ support b) :
    ∃ χ η : Test, Disjoint (tsupport χ) (support b) ∧
      (∀ᶠ y in 𝓝 x, η y = 1) ∧
      (∀ y, χ y ≠ 1 → η y = 0) := by
  obtain ⟨U,hU,hxU,hvan⟩ := (support_local_iff b x).mp hx
  have hdisj : Disjoint U (support b) :=
    Distribution.IsVanishingOn.disjoint_dsupport hvan hU
  let f : Angle → ℂ := unitChar
  have hf : Continuous f := unitChar.cont
  have hcl : IsClosed (f '' Uᶜ) := (hU.isClosed_compl.isCompact.image hf).isClosed
  have hx' : f x ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨y,hy,hfy⟩
    exact hy (unitChar_injective hfy ▸ hxU)
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (f x) hx'
  have hs : tsupport (bumpTest x r hr) ⊆ U := by
    intro y hy
    have hclose := bumpTest_support x r hr hy
    have hball : f y ∈ ball (f x) r := closedBall_subset_ball (by linarith : r/2 < r) hclose
    by_contra hn
    exact (hrball hball) ⟨y,hn,rfl⟩
  exact ⟨bumpTest x r hr, bumpTest x (r/4) (by positivity),
    hdisj.mono_left hs, bumpTest_one_near x (r/4) (by positivity),
    fun y => bumpTest_nested x y r hr⟩

theorem pole_eq_center (x y : Angle) (h : 1 - unitChar x * invChar y = 0) : y = x := by
  have he : unitChar x * invChar y = 1 := (sub_eq_zero.mp h).symm
  have hy := char_mul_inv y
  have hn : invChar y ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hy
    norm_num at hy
  exact unitChar_injective (mul_right_cancel₀ hn (hy.trans he.symm))

/-- The denominator vanishes only at the center. Since η=1 near
that center, division of 1-η by the denominator extends smoothly
by zero, using total division at its zero. -/
def safeInverse (x : Angle) (η : Test) (hη : ∀ᶠ y in 𝓝 x, η y = 1) : Test where
  f := fun y => (1-η y)/(1-unitChar x*invChar y)
  cont := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : 1-unitChar x*invChar y = 0
    · have he := pole_eq_center x y hy
      subst y
      have hc : ContinuousAt (fun _ : Angle => (0 : ℂ)) x := continuousAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hη] with y hy
      rw [hy, sub_self, zero_div]
    · exact (continuousAt_const.sub η.cont.continuousAt).div
        (continuousAt_const.sub (invChar.cont.continuousAt.const_mul _)) hy
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 1-unitChar x*invChar (t : Angle) = 0
    · have he := pole_eq_center x (t : Angle) ht
      have hcoe : Continuous (fun r : ℝ => (r : Angle)) := AddCircle.continuous_mk' (2*Real.pi)
      have hη' : ∀ᶠ r : ℝ in 𝓝 t, η (r : Angle) = 1 :=
        (hcoe.continuousAt (x := t)).eventually (by change ∀ᶠ y in 𝓝 (t : Angle), η y = 1; rw [he]; exact hη)
      have hc : ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℂ)) t := contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hη'] with r hr
      rw [hr, sub_self, zero_div]
    · have hn : ContDiffAt ℝ 2 (fun r : ℝ => 1-η (r : Angle)) t :=
        contDiffAt_const.sub η.smooth.contDiffAt
      have hd : ContDiffAt ℝ 2 (fun r : ℝ => 1-unitChar x*invChar (r : Angle)) t :=
        by
          simpa using! (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => (1:ℂ)) t).sub
            ((contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => unitChar x) t).mul invChar.smooth.contDiffAt)
      simpa only [div_eq_mul_inv] using! hn.mul (hd.inv ht)

@[simp] theorem safeInverse_apply (x : Angle) (η : Test) (hη : ∀ᶠ y in 𝓝 x, η y = 1) (y : Angle) :
    safeInverse x η hη y = (1-η y)/(1-unitChar x*invChar y) := rfl

theorem kernel_denom_ne (z : ℂ) (hz : ‖z‖ ≠ 1) (x : Angle) :
    1-z*invChar x ≠ 0 := by
  intro h
  have he : z*invChar x = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm he
  rw [norm_mul, invChar_norm, mul_one, norm_one] at hn
  exact hz hn

def kernelTest (z : ℂ) (hz : ‖z‖ ≠ 1) : Test :=
  testDiv testOne (denom z invChar) (kernel_denom_ne z hz)

theorem kernelTest_apply (z : ℂ) (hz : ‖z‖ ≠ 1) (x : Angle) :
    kernelTest z hz x = (1-z*invChar x)⁻¹ := by
  change 1/(1-z*invChar x) = _
  rw [one_div]

/-- The holomorphic test pairing that equals the Cauchy transform off
the circle in a neighborhood of a point outside the support. -/
theorem local_cauchy_continuation (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (x : Angle) (hx : x ∉ support b) :
    ∃ r > 0, ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball (unitChar x) r) ∧
      ∀ z ∈ ball (unitChar x) r, ∀ hz : ‖z‖ ≠ 1,
        Q z = pairing b (kernelTest z hz) := by
  obtain ⟨χ,η,hχ,hη,hNest⟩ := exists_bump_pair b x hx
  let v := safeInverse x η hη
  let α := testSub testOne χ
  let ψ := testMul α v
  let u := testMul invChar v
  let z₀ := unitChar x
  let r := 1/(normsum u+1)
  have hr : 0 < r := by dsimp [r]; have := normsum_nonneg u; positivity
  let Q := fun z => rationalPair b ψ u (z-z₀)
  have hsmall (z : ℂ) (hz : z ∈ ball z₀ r) : ‖z-z₀‖*normsum u < 1 := by
    have hn : ‖z-z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h := (lt_div_iff₀ (by linarith [normsum_nonneg u] : 0 < normsum u+1)).mp hn
    nlinarith [norm_nonneg (z-z₀)]
  refine ⟨r,hr,Q,?_,?_⟩
  · intro z hz
    have hd := rationalPair_deriv_at b C hb ψ u (z-z₀) (denom_ne_zero u _ (hsmall z hz))
    exact (hd.comp z (differentiableAt_id.sub_const z₀)).differentiableWithinAt
  · intro z hz hz'
    have hs := hsmall z hz
    have htest : rationalTest ψ u (z-z₀) hs = testMul α (kernelTest z hz') := by
      apply test_ext
      intro y
      simp only [rational_apply, ψ, α, u, testMul_apply, testSub_apply, testOne_apply,
        kernelTest_apply, v, safeInverse_apply, z₀]
      by_cases hy : χ y = 1
      · simp [hy]
      · have hη₀ := hNest y hy
        rw [hη₀, sub_zero]
        have hne₀ : 1 - unitChar x*invChar y ≠ 0 := by
          intro h
          have he := pole_eq_center x y h
          subst y
          have hηx : η x = 1 := hη.self_of_nhds
          rw [hηx] at hη₀
          norm_num at hη₀
        have hne₁ : 1-z*invChar y ≠ 0 := kernel_denom_ne z hz' y
        have hne₂ := denom_ne_zero u (z-z₀) hs y
        change 1-(z-unitChar x)*(invChar y*((1-η y)/(1-unitChar x*invChar y))) ≠ 0 at hne₂
        rw [hη₀,sub_zero] at hne₂
        field_simp [hne₀,hne₁,hne₂]
        ring
    change rationalPair b ψ u (z-z₀) = _
    rw [rationalPair_eq b ψ u _ hs, htest]
    exact cutoff_pairing b C hb χ (kernelTest z hz') hχ

end Ransford.Wiener
#print axioms Ransford.Wiener.char_mul_inv
#print axioms Ransford.Wiener.bumpTest_support
#print axioms Ransford.Wiener.bumpTest_one_near
#print axioms Ransford.Wiener.bumpTest_nested
#print axioms Ransford.Wiener.exists_bump_pair
#print axioms Ransford.Wiener.pole_eq_center
#print axioms Ransford.Wiener.safeInverse_apply
#print axioms Ransford.Wiener.local_cauchy_continuation

