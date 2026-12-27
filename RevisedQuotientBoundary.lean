import RevisedRemark

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000
local notation "Ang" => Ransford.Support.Angle

/-- Rotation back preserves the local PF property, just as for PM. -/
theorem rotate_localPF_back (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (V : Set Ang)
    (h : LocalPFBoundary (rotatedCoeffs a (ζ x)) V) :
    LocalPFBoundary a ((fun y : Ang => y-x) ⁻¹' V) := by
  obtain ⟨g,hg,hb⟩ := h
  let hsub (φ : Test) (hs : tsupport φ ⊆ (fun y : Ang => y-x) ⁻¹' V) :
      tsupport (translateTest x φ) ⊆ V := by
    intro y hy
    have hy' := hs (translateTest_support x φ hy)
    simpa using hy'
  refine ⟨fun φ => g (translateTest x φ), ?_, ?_⟩
  · intro φ hφ hs
    apply (hg _ (translateTest_smooth x φ hφ) (hsub φ hs)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (radialPair_rotate a ha x t ht φ).symm
  · intro φ hφ hs
    have hdec := hb _ (translateTest_smooth x φ hφ) (hsub φ hs)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm : Tendsto (fun n : ℤ => ‖g (testMul (testMonomial (-n)) (translateTest x φ))‖) cofinite (𝓝 (0:ℝ)) := by simpa using hdec.norm
    apply hnorm.congr'
    filter_upwards [] with n
    have he : translateTest x (testMul (testMonomial (-n)) φ) =
        testScale (AddCircle.fourier (-n) x) (testMul (testMonomial (-n)) (translateTest x φ)) := by
      apply DFunLike.ext
      intro y
      simp only [translateTest_apply,testMul_apply,testScale_apply]
      change AddCircle.fourier (-n) (y+x) * φ (y+x) =
        AddCircle.fourier (-n) x * (AddCircle.fourier (-n) y * φ (y+x))
      rw [char_add_angle]
      ring
    rw [he,g_scale_of_radial _ V g hg _
      (smoothTest_mul _ _ (smoothTest_monomial _) (translateTest_smooth x φ hφ))
      ((tsupport_mul_subset_right (f := testMonomial (-n)) (g := translateTest x φ)).trans (hsub φ hs)),
      norm_mul,show ‖AddCircle.fourier (-n) x‖ = 1 from Circle.norm_coe _,one_mul]

theorem char_neg_angle (x : Ang) : ζ (-x) = (ζ x)⁻¹ := by
  change AddCircle.fourier 1 (-x) = (AddCircle.fourier 1 x)⁻¹
  have h := char_add_angle 1 x (-x)
  rw [add_neg_cancel,show AddCircle.fourier (T := 2*Real.pi) 1 0 = 1 by simp] at h
  have hn : AddCircle.fourier (T := 2*Real.pi) 1 x ≠ 0 := Circle.coe_ne_zero _
  rw [← one_div]
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact h.symm

theorem rotation_inverse (a : ℕ → ℂ) (x : Ang) :
    rotatedCoeffs (rotatedCoeffs a (ζ x)) (ζ (-x)) = a := by
  funext n
  unfold rotatedCoeffs
  rw [char_neg_angle,mul_assoc,← mul_pow,mul_inv_cancel₀ (by
    have h : ‖ζ x‖ = 1 := char_norm x
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)),one_pow,mul_one]

def rawNormalizedQuotient (a : ℕ → ℂ) (x : Ang) (c : ℂ) : ℕ → ℂ :=
  rotatedCoeffs (quotientCoeffs (rotatedCoeffs a (ζ x)) c) (ζ (-x))

theorem rawNormalized_TaylorInside (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (c : ℂ) :
    TaylorInside (rawNormalizedQuotient a x c) :=
  rotated_TaylorInside _ (quotient_TaylorInside_general _ c (rotated_TaylorInside a ha _ (char_norm x))) _ (char_norm (-x))

theorem rawNormalized_quotient_F (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (c z : ℂ) (hz : ‖z‖ < 1) :
    F (rawNormalizedQuotient a x c) 0 z = (ζ x) * ((F a 0 z-c)/(z-ζ x)) := by
  unfold rawNormalizedQuotient
  rw [rotated_F,quotient_F_general (rotatedCoeffs a (ζ x)) c (rotated_TaylorInside a ha (ζ x) (char_norm x)),rotated_F,char_neg_angle]
  · have hn : ζ x ≠ 0 := by
      have h : ‖ζ x‖ = 1 := char_norm x
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    have hz' : z-ζ x ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,show ‖ζ x‖ = 1 from char_norm x] at hz
      exact lt_irrefl _ hz
    rw [show ζ x * ((ζ x)⁻¹*z) = z by rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]]
    field_simp
  · rw [norm_mul,show ‖ζ (-x)‖ = 1 from char_norm (-x),one_mul]
    exact hz

theorem raw_rotate_centered (a : ℕ → ℂ) (x : Ang) (c : ℂ) :
    rotatedCoeffs (rawNormalizedQuotient a x c) (ζ x) = quotientCoeffs (rotatedCoeffs a (ζ x)) c := by
  unfold rawNormalizedQuotient
  simpa using rotation_inverse (quotientCoeffs (rotatedCoeffs a (ζ x)) c) (-x)

/-- From local boundary data of the normalized analytic quotient at ζ to
the centered quotient boundary hypothesis used in the actual proof. -/
theorem rawPF_to_centered (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (c : ℂ)
    (W : Set Ang) (hW : IsOpen W) (hx : x ∈ W)
    (h : LocalPFBoundary (rawNormalizedQuotient a x c) W) : QuotientPFAt a x c := by
  let q := quotientCoeffs (rotatedCoeffs a (ζ x)) c
  have hq : TaylorInside q := quotient_TaylorInside_general _ _ (rotated_TaylorInside a ha _ (char_norm x))
  let V := (fun y : Ang => y-(-x)) ⁻¹' W
  refine ⟨V,hW.preimage (continuous_id.sub continuous_const),?_,rotate_localPF_back q hq (-x) W h⟩
  simpa [V] using hx

theorem rawPM_to_centered (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang)
    (W : Set Ang) (hW : IsOpen W) (hx : x ∈ W)
    (h : LocalPMBoundary (rawNormalizedQuotient a x 0) W) : QuotientPMAt a x := by
  let q := quotientCoeffs (rotatedCoeffs a (ζ x)) 0
  have hq : TaylorInside q := quotient_TaylorInside_general _ _ (rotated_TaylorInside a ha _ (char_norm x))
  let V := (fun y : Ang => y-(-x)) ⁻¹' W
  refine ⟨V,hW.preimage (continuous_id.sub continuous_const),?_,rotate_localPM_back q hq (-x) W h⟩
  simpa [V] using hx

theorem corollary_1_2_raw_quotient (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) (x : Ang) (c : ℂ)
    (W : Set Ang) (hW : IsOpen W) (hx : x ∈ W)
    (hq : LocalPFBoundary (rawNormalizedQuotient a x c) W) :
    Tendsto (fun N => S_N a N (ζ x)) atTop (𝓝 c) :=
  corollary_1_2_revised a E hE ha hbounded hpf x c (rawPF_to_centered a ha x c W hW hx hq)

theorem remark_4_4_raw_quotient (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, ∃ W : Set Ang, IsOpen W ∧ x ∈ W ∧ LocalPMBoundary (rawNormalizedQuotient a x 0) W) :
    Tendsto a atTop (𝓝 0) ∧ LocalPFBoundary a Set.univ := by
  apply remark_4_4_revised a E hE ha hpf
  intro x hx
  obtain ⟨W,hW,hx',hq⟩ := hpm x hx
  exact rawPM_to_centered a ha x W hW hx' hq

end Ransford.Manuscript
#print axioms Ransford.Manuscript.rawNormalized_quotient_F
#print axioms Ransford.Manuscript.corollary_1_2_raw_quotient
#print axioms Ransford.Manuscript.remark_4_4_raw_quotient
