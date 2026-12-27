import RevisedQuotientBoundary

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 400000
local notation "Ang" => Ransford.Support.Angle

def scaleCoeffs (d : ℂ) (a : ℕ → ℂ) : ℕ → ℂ := fun n => d * a n

theorem scale_TaylorInside (d : ℂ) (a : ℕ → ℂ) (ha : TaylorInside a) :
    TaylorInside (scaleCoeffs d a) := by
  intro r hr hr1
  simpa [scaleCoeffs,norm_mul,mul_assoc] using (ha r hr hr1).mul_left ‖d‖

theorem scale_F (d : ℂ) (a : ℕ → ℂ) (z : ℂ) :
    F (scaleCoeffs d a) 0 z = d * F a 0 z := by
  unfold F scaleCoeffs
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

theorem scale_radialPair (d : ℂ) (a : ℕ → ℂ) (ha : TaylorInside a) (t : ℝ) (ht : 0<t) (φ : Test) :
    pairing (radialCoeffs (scaleCoeffs d a) t) φ = d * pairing (radialCoeffs a t) φ := by
  rw [radialPair_actual _ (scale_TaylorInside d a ha) t ht φ,radialPair_actual a ha t ht φ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [scale_F,mul_assoc]

theorem scale_localPF (d : ℂ) (a : ℕ → ℂ) (ha : TaylorInside a) (V : Set Ang)
    (h : LocalPFBoundary a V) : LocalPFBoundary (scaleCoeffs d a) V := by
  obtain ⟨g,hg,hb⟩ := h
  refine ⟨fun φ => d*g φ,?_,?_⟩
  · intro φ hφ hs
    apply (tendsto_const_nhds.mul (hg φ hφ hs) (a := d)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (scale_radialPair d a ha t ht φ).symm
  · intro φ hφ hs
    simpa using tendsto_const_nhds.mul (hb φ hφ hs) (a := d)

theorem scale_localPM (d : ℂ) (a : ℕ → ℂ) (ha : TaylorInside a) (V : Set Ang)
    (h : LocalPMBoundary a V) : LocalPMBoundary (scaleCoeffs d a) V := by
  obtain ⟨g,hg,hb⟩ := h
  refine ⟨fun φ => d*g φ,?_,?_⟩
  · intro φ hφ hs
    apply (tendsto_const_nhds.mul (hg φ hφ hs) (a := d)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (scale_radialPair d a ha t ht φ).symm
  · intro φ hφ hs
    obtain ⟨M,hM⟩ := hb φ hφ hs
    refine ⟨‖d‖*M,fun n => ?_⟩
    change ‖d*g (testMul (testMonomial (-n)) φ)‖ ≤ ‖d‖*M
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)

theorem zeta_ne_zero (x : Ang) : ζ x ≠ 0 := by
  have h : ‖ζ x‖ = 1 := char_norm x
  exact norm_ne_zero_iff.mp (by rw [h]; norm_num)

/-- Taylor coefficients of the actual, unnormalised quotient in the paper. -/
def actualQuotient (a : ℕ → ℂ) (x : Ang) (c : ℂ) : ℕ → ℂ :=
  scaleCoeffs (ζ x)⁻¹ (rawNormalizedQuotient a x c)

theorem actualQuotient_TaylorInside (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (c : ℂ) :
    TaylorInside (actualQuotient a x c) :=
  scale_TaylorInside _ _ (rawNormalized_TaylorInside a ha x c)

theorem actualQuotient_F (a : ℕ → ℂ) (ha : TaylorInside a) (x : Ang) (c z : ℂ) (hz : ‖z‖ < 1) :
    F (actualQuotient a x c) 0 z = (F a 0 z-c)/(z-ζ x) := by
  rw [actualQuotient,scale_F,rawNormalized_quotient_F a ha x c z hz,← mul_assoc,inv_mul_cancel₀ (zeta_ne_zero x),one_mul]

theorem actualQuotient_normalize (a : ℕ → ℂ) (x : Ang) (c : ℂ) :
    scaleCoeffs (ζ x) (actualQuotient a x c) = rawNormalizedQuotient a x c := by
  funext n
  unfold actualQuotient scaleCoeffs
  rw [← mul_assoc,mul_inv_cancel₀ (zeta_ne_zero x),one_mul]

/-- Corollary 1.2, first assertion, exactly for (f(z)-c)/(z-ζ). -/
theorem corollary_1_2_actual (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) (x : Ang) (c : ℂ)
    (W : Set Ang) (hW : IsOpen W) (hx : x ∈ W)
    (hq : LocalPFBoundary (actualQuotient a x c) W) :
    Tendsto (fun N => S_N a N (ζ x)) atTop (𝓝 c) := by
  have h := scale_localPF (ζ x) _ (actualQuotient_TaylorInside a ha x c) W hq
  rw [actualQuotient_normalize] at h
  exact corollary_1_2_raw_quotient a E hE ha hbounded hpf x c W hW hx h

/-- Remark 4.4, exact quotient hypothesis f(z)/(z-ζ). -/
theorem remark_4_4_actual (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, ∃ W : Set Ang, IsOpen W ∧ x ∈ W ∧ LocalPMBoundary (actualQuotient a x 0) W) :
    Tendsto a atTop (𝓝 0) ∧ LocalPFBoundary a Set.univ := by
  apply remark_4_4_raw_quotient a E hE ha hpf
  intro x hx
  obtain ⟨W,hW,hxW,hq⟩ := hpm x hx
  have h := scale_localPM (ζ x) _ (actualQuotient_TaylorInside a ha x 0) W hq
  rw [actualQuotient_normalize] at h
  exact ⟨W,hW,hxW,h⟩

end Ransford.Manuscript
#print axioms Ransford.Manuscript.actualQuotient_F
#print axioms Ransford.Manuscript.theorem_1_1_revised_full
#print axioms Ransford.Manuscript.corollary_1_2_actual
#print axioms Ransford.Manuscript.corollary_1_2_regular_revised
#print axioms Ransford.Manuscript.remark_4_4_actual
