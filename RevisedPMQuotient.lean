import RevisedPMGlue
import RevisedQuotientGeneral

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000

local notation "Ang" => Ransford.Support.Angle

theorem radialF_continuous (a : ℕ → ℂ) (ha : TaylorInside a) (t : ℝ) (ht : 0 < t) :
    Continuous (fun x : Ang => F a 0 (radialCircle t x)) := by
  simp_rw [← radialSeries_actual a ha t ht]
  apply continuous_tsum (u := fun k : ℤ => ‖radialCoeffs a t k‖)
  · intro k
    exact (AddCircle.fourier k).continuous.const_mul _
  · exact radialCoeffs_norm_summable a ha t ht
  · intro k x
    rw [norm_mul,show ‖AddCircle.fourier k x‖ = 1 from Circle.norm_coe _,mul_one]

theorem quotient_radial_pair (a : ℕ → ℂ) (ha : TaylorInside a) (t : ℝ) (ht : 0 < t) (φ : Test) :
    pairing (radialCoeffs a t) φ =
      (Real.exp (-t) : ℂ) * pairing (radialCoeffs (quotientCoeffs a 0) t) (testMul (testMonomial 1) φ) -
      pairing (radialCoeffs (quotientCoeffs a 0) t) φ := by
  let q := quotientCoeffs a 0
  have hq := quotient_TaylorInside_general a 0 ha
  rw [radialPair_actual a ha t ht φ,radialPair_actual q hq t ht _,radialPair_actual q hq t ht φ]
  rw [← integral_const_mul,← integral_sub]
  · apply integral_congr_ae
    filter_upwards [] with x
    have hz : ‖radialCircle t x‖ < 1 := by rw [radialCircle_norm]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hz1 : radialCircle t x - 1 ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,norm_one] at hz
      exact lt_irrefl _ hz
    have h := (eq_div_iff hz1).mp (quotient_F_general a 0 ha _ hz)
    rw [sub_zero] at h
    change F a 0 (radialCircle t x) * φ x =
      (Real.exp (-t) : ℂ) * (F q 0 (radialCircle t x) * (AddCircle.fourier 1 x * φ x)) - F q 0 (radialCircle t x) * φ x
    rw [← h,radialCircle]
    ring
  · exact Continuous.integrable_of_hasCompactSupport
      (((radialF_continuous q hq t ht).mul (testMul (testMonomial 1) φ).cont).const_mul _) (HasCompactSupport.of_compactSpace _)
  · exact Continuous.integrable_of_hasCompactSupport
      ((radialF_continuous q hq t ht).mul φ.cont) (HasCompactSupport.of_compactSpace _)

theorem quotient_PM_implies_local_PM (a : ℕ → ℂ) (ha : TaylorInside a) (V : Set Ang)
    (h : LocalPMBoundary (quotientCoeffs a 0) V) : LocalPMBoundary a V := by
  obtain ⟨g,hg,hb⟩ := h
  let m := testMonomial 1
  refine ⟨fun φ => g (testMul m φ) - g φ, ?_, ?_⟩
  · intro φ hφ hs
    have h1 := hg (testMul m φ) (smoothTest_mul _ _ (smoothTest_monomial _) hφ)
      ((tsupport_mul_subset_right (f := m) (g := φ)).trans hs)
    have h2 := hg φ hφ hs
    have he : Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have hlim := (he.mul h1).sub h2
    rw [one_mul] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (quotient_radial_pair a ha t ht φ).symm
  · intro φ hφ hs
    obtain ⟨M,hM⟩ := hb φ hφ hs
    obtain ⟨N,hN⟩ := hb (testMul m φ) (smoothTest_mul _ _ (smoothTest_monomial _) hφ)
      ((tsupport_mul_subset_right (f := m) (g := φ)).trans hs)
    refine ⟨N+M,fun n => ?_⟩
    have he : testMul m (testMul (testMonomial (-n)) φ) =
        testMul (testMonomial (-n)) (testMul m φ) := DFunLike.ext _ _ fun x => by simp; ring
    dsimp only
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hN n) (hM n))

def translateTest (x : Ang) (φ : Test) : Test where
  f := fun y => φ (y+x)
  cont := φ.cont.comp (continuous_id.add continuous_const)
  smooth := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    change ContDiff ℝ 2 (fun y : ℝ => φ ((y : Ang)+(u : Ang)))
    simp_rw [← AddCircle.coe_add]
    exact φ.smooth.comp (contDiff_id.add contDiff_const)

@[simp] theorem translateTest_apply (x : Ang) (φ : Test) (y : Ang) :
    translateTest x φ y = φ (y+x) := rfl

theorem translateTest_smooth (x : Ang) (φ : Test) (hφ : SmoothTest φ) : SmoothTest (translateTest x φ) := by
  obtain ⟨u,rfl⟩ := Quotient.exists_rep x
  unfold SmoothTest at *
  simp_rw [translateTest_apply,← AddCircle.coe_add]
  exact hφ.comp (contDiff_id.add contDiff_const)

theorem translateTest_support (x : Ang) (φ : Test) :
    tsupport (translateTest x φ) ⊆ (fun y : Ang => y+x) ⁻¹' tsupport φ := by
  apply closure_minimal _ (isClosed_closure.preimage (continuous_id.add continuous_const))
  intro y hy
  exact subset_tsupport φ hy

theorem char_add_angle (n : ℤ) (x y : Ang) :
    AddCircle.fourier n (x+y) = AddCircle.fourier n x * AddCircle.fourier n y := by
  simp [AddCircle.fourier_apply,AddCircle.toCircle_add,Circle.coe_mul]

theorem radialPair_rotate (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (t : ℝ) (ht : 0 < t) (φ : Test) :
    pairing (radialCoeffs a t) φ =
      pairing (radialCoeffs (rotatedCoeffs a (ζ x)) t) (translateTest x φ) := by
  rw [radialPair_actual a ha t ht φ,
    radialPair_actual (rotatedCoeffs a (ζ x)) (rotated_TaylorInside a ha (ζ x) (char_norm x)) t ht _]
  rw [← integral_add_right_eq_self (fun y : Ang => F a 0 (radialCircle t y) * φ y) x]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [translateTest_apply,rotated_F]
  congr 2
  unfold radialCircle
  rw [char_add_angle]
  change (Real.exp (-t) : ℂ) * (AddCircle.fourier 1 y * AddCircle.fourier 1 x) =
    AddCircle.fourier 1 x * ((Real.exp (-t) : ℂ) * AddCircle.fourier 1 y)
  ring

theorem g_scale_of_radial (a : ℕ → ℂ) (V : Set Ang) (g : Test → ℂ)
    (hg : ∀ φ : Test, SmoothTest φ → tsupport φ ⊆ V →
      Tendsto (fun t : ℝ => pairing (radialCoeffs a t) φ) (𝓝[>] (0:ℝ)) (𝓝 (g φ)))
    (φ : Test) (hφ : SmoothTest φ) (hs : tsupport φ ⊆ V) (c : ℂ) :
    g (testScale c φ) = c * g φ := by
  have hsm : SmoothTest (testScale c φ) := by
    unfold SmoothTest
    exact contDiff_const.mul hφ
  have hsub : tsupport (testScale c φ) ⊆ V := by
    apply (closure_mono ?_).trans hs
    intro y hy hzero
    exact hy (by simp [hzero])
  apply tendsto_nhds_unique (hg _ hsm hsub)
  simpa only [pairing_scale] using tendsto_const_nhds.mul (hg φ hφ hs) (a := c)

theorem rotate_localPM_back (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (V : Set Ang)
    (h : LocalPMBoundary (rotatedCoeffs a (ζ x)) V) :
    LocalPMBoundary a ((fun y : Ang => y-x) ⁻¹' V) := by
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
    obtain ⟨M,hM⟩ := hb _ (translateTest_smooth x φ hφ) (hsub φ hs)
    refine ⟨M,fun n => ?_⟩
    have he : translateTest x (testMul (testMonomial (-n)) φ) =
        testScale (AddCircle.fourier (-n) x) (testMul (testMonomial (-n)) (translateTest x φ)) := by
      apply DFunLike.ext
      intro y
      simp only [translateTest_apply,testMul_apply,testScale_apply]
      change AddCircle.fourier (-n) (y+x) * φ (y+x) =
        AddCircle.fourier (-n) x * (AddCircle.fourier (-n) y * φ (y+x))
      rw [char_add_angle]
      ring
    dsimp only
    rw [he,g_scale_of_radial _ V g hg _
      (smoothTest_mul _ _ (smoothTest_monomial _) (translateTest_smooth x φ hφ))
      ((tsupport_mul_subset_right (f := testMonomial (-n)) (g := translateTest x φ)).trans (hsub φ hs)),
      norm_mul,show ‖AddCircle.fourier (-n) x‖ = 1 from Circle.norm_coe _,one_mul]
    exact hM n

end Ransford.Manuscript
#print axioms Ransford.Manuscript.quotient_PM_implies_local_PM
#print axioms Ransford.Manuscript.rotate_localPM_back
