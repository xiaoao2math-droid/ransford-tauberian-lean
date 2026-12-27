import RevisedPMQuotient

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000
local notation "Ang" => Ransford.Support.Angle

/-- The boundary condition on f/(z-ζ), in the local angular coordinate
centred at ζ, with the harmless nonzero scalar ζ absorbed. -/
def QuotientPMAt (a : ℕ → ℂ) (x : Ang) : Prop :=
  ∃ V : Set Ang, IsOpen V ∧ (0 : Ang) ∈ V ∧
    LocalPMBoundary (quotientCoeffs (rotatedCoeffs a (ζ x)) 0) V

theorem remark_4_4_bounded (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, QuotientPMAt a x) :
    ∀ x ∈ E, ∃ M : ℝ, ∀ n, ‖S_N a n (ζ x)‖ ≤ M := by
  have hcover (x : Ang) : ∃ V : Set Ang, IsOpen V ∧ x ∈ V ∧ LocalPMBoundary a V := by
    by_cases hx : x ∈ E
    · obtain ⟨V,hV,h0,hq⟩ := hpm x hx
      let W := (fun y : Ang => y-x) ⁻¹' V
      have hW : IsOpen W := hV.preimage (continuous_id.sub continuous_const)
      have hxW : x ∈ W := by simpa [W] using h0
      have hpmrot := quotient_PM_implies_local_PM (rotatedCoeffs a (ζ x))
        (rotated_TaylorInside a ha (ζ x) (char_norm x)) V hq
      exact ⟨W,hW,hxW,rotate_localPM_back a ha x V hpmrot⟩
    · exact ⟨Eᶜ,hE.isOpen_compl,hx,localPF_to_PM a Eᶜ hpf⟩
  obtain ⟨C,hC⟩ := localPM_cover_bounded a ha hcover
  intro x hx
  obtain ⟨V,hV,h0,hq⟩ := hpm x hx
  have hCa (n : ℕ) : ‖rotatedCoeffs a (ζ x) n‖ ≤ C := by
    simpa [rotatedCoeffs,norm_mul,norm_pow,show ‖ζ x‖ = 1 from char_norm x] using hC n
  obtain ⟨M,hM⟩ := cited_tauberian_pm_at_one (rotatedCoeffs a (ζ x)) 0 C hCa V hV h0 (by simpa using hq)
  exact ⟨M,fun n => by simpa only [rotated_partialSum] using hM n⟩

/-- Remark 4.4: the conclusion of Theorem 1.1 with the local-PM quotient
hypothesis in place of the pointwise partial-sum bound. -/
theorem remark_4_4_revised (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, QuotientPMAt a x) :
    Tendsto a atTop (𝓝 0) ∧ LocalPFBoundary a Set.univ := by
  exact theorem_1_1_revised_full a E hE ha (remark_4_4_bounded a E hE ha hpf hpm) hpf

theorem remark_4_4_corollary (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, QuotientPMAt a x) (x : Ang) (c : ℂ)
    (hq : QuotientPFAt a x c) : Tendsto (fun N => S_N a N (ζ x)) atTop (𝓝 c) :=
  corollary_1_2_revised a E hE ha (remark_4_4_bounded a E hE ha hpf hpm) hpf x c hq

theorem remark_4_4_regular (a : ℕ → ℂ) (E : Set Ang)
    (hE : IsClosed E) (ha : TaylorInside a) (hpf : LocalPFBoundary a Eᶜ)
    (hpm : ∀ x ∈ E, QuotientPMAt a x) (I : Set Ang) (hI : IsCompact I)
    (hIR : ∀ x ∈ I, RegularAt a x) :
    TendstoUniformlyOn (fun N x => S_N a N (ζ x)) (circleBoundary a) atTop I :=
  corollary_1_2_regular_revised a E hE ha (remark_4_4_bounded a E hE ha hpf hpm) hpf I hI hIR

end Ransford.Manuscript
#print axioms Ransford.Manuscript.remark_4_4_revised
#print axioms Ransford.Manuscript.remark_4_4_corollary
#print axioms Ransford.Manuscript.remark_4_4_regular
