import RansfordManuscriptCutoff

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

def multiplier (X : Set Ransford.Support.Angle) (β : Test)
    (hβ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, β y = 1) (x : Ransford.Support.Angle) : Test := by
  classical
  exact if hx : x ∈ X then safeInverse x β (hβ x hx) else testZero

theorem multiplier_factor (X : Set Ransford.Support.Angle) (β : Test)
    (hβ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, β y = 1)
    (x : Ransford.Support.Angle) (hx : x ∈ X) (y : Ransford.Support.Angle) :
    (1-unitChar x*invChar y)*multiplier X β hβ x y = testSub testOne β y := by
  rw [multiplier, dite_eq_left hx, safeInverse_apply, testSub_apply, testOne_apply]
  by_cases hd : 1-unitChar x*invChar y = 0
  · have hy := pole_eq_center x y hd
    subst y
    rw [hd, zero_mul, (hβ x hx).self_of_nhds, sub_self]
  · field_simp

/-- Uniform C² control of the manuscript's m_x. The joint quotient is
smooth on an open neighborhood of the compact parameter rectangle:
where its denominator is zero, its numerator vanishes identically
nearby. We take two derivatives in the second coordinate. -/
theorem multiplier_uniform_C2 (X : Set Ransford.Support.Angle) (hX : IsCompact X) (β : Test)
    (hβ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, β y = 1) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ X, ∀ t ∈ Icc (0 : ℝ) (2*Real.pi),
      ‖multiplier X β hβ x (t : Ransford.Support.Angle)‖ ≤ C ∧
      ‖deriv (deriv (fun u : ℝ => multiplier X β hβ x (u : Ransford.Support.Angle))) t‖ ≤ C := by
  let φ : ℂ × ℝ → ℂ := fun p => 1-β (p.2 : Ransford.Support.Angle)
  let ψ : ℂ × ℝ → ℂ := fun p => 1-p.1*invChar (p.2 : Ransford.Support.Angle)
  let M : ℂ × ℝ → ℂ := fun p => φ p / ψ p
  have hφ : ContDiff ℝ 2 φ := contDiff_const.sub (β.smooth.comp contDiff_snd)
  have hψ : ContDiff ℝ 2 ψ := contDiff_const.sub (contDiff_fst.mul (invChar.smooth.comp contDiff_snd))
  let O : Set (ℂ × ℝ) := {p | ψ p ≠ 0} ∪ (Prod.snd ⁻¹' interior {t : ℝ | β (t : Ransford.Support.Angle) = 1})
  have hO : IsOpen O := (isClosed_eq hψ.continuous continuous_const).isOpen_compl.union
    (isOpen_interior.preimage continuous_snd)
  have hsmooth : ContDiffOn ℝ 2 M O := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    rcases hp with hp | hp
    · simpa only [div_eq_mul_inv, M, Pi.inv_apply] using! (hφ.contDiffAt.mul (hψ.contDiffAt.inv hp))
    · have hh : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q.2 ∈ interior {t : ℝ | β (t : Ransford.Support.Angle) = 1} :=
        continuous_snd.continuousAt (isOpen_interior.mem_nhds hp)
      have hz : ContDiffAt ℝ 2 (fun _ : ℂ × ℝ => (0 : ℂ)) p := contDiffAt_const
      apply hz.congr_of_eventuallyEq
      filter_upwards [hh] with q hq
      have he : β (q.2 : Ransford.Support.Angle) = 1 := interior_subset hq
      simp [M,φ,he]
  let K := (unitChar '' X) ×ˢ Icc (0 : ℝ) (2*Real.pi)
  have hK : IsCompact K := (hX.image unitChar.cont).prod isCompact_Icc
  have hKO : K ⊆ O := by
    rintro ⟨z,t⟩ ⟨⟨x,hx,rfl⟩,ht⟩
    by_cases hd : ψ (unitChar x,t) = 0
    · right
      have he : (t : Ransford.Support.Angle) = x := pole_eq_center x _ hd
      change t ∈ interior {t : ℝ | β (t : Ransford.Support.Angle) = 1}
      apply mem_interior_iff_mem_nhds.mpr
      have hc : Continuous (fun u : ℝ => (u : Ransford.Support.Angle)) := AddCircle.continuous_mk' _
      have h : ∀ᶠ y in 𝓝 (t : Ransford.Support.Angle), β y = 1 := by rw [he]; exact hβ x hx
      exact hc.continuousAt.eventually h
    · exact Or.inl hd
  let e : ℂ × ℝ := (0,1)
  let D : ℂ × ℝ → ℂ := fun p => fderiv ℝ M p e
  let D₂ : ℂ × ℝ → ℂ := fun p => fderiv ℝ D p e
  have hD : ContDiffOn ℝ 1 D O :=
    (hsmooth.fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffOn_const
  have hD₂ : ContinuousOn D₂ O :=
    (hD.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hsmooth.continuousOn.mono hKO)
  obtain ⟨B₂,hB₂⟩ := hK.exists_bound_of_continuousOn (hD₂.mono hKO)
  refine ⟨max (max B B₂) 0, le_max_right _ _, ?_⟩
  intro x hx t ht
  have hpoint (u : ℝ) : multiplier X β hβ x (u : Ransford.Support.Angle) = M (unitChar x,u) := by
    rw [multiplier,dite_eq_left hx,safeInverse_apply]
  have hpK : (unitChar x,t) ∈ K := ⟨⟨x,hx,rfl⟩,ht⟩
  have hpO : (unitChar x,t) ∈ O := hKO hpK
  have hslice (u : ℝ) (hu : (unitChar x,u) ∈ O) :
      deriv (fun v : ℝ => M (unitChar x,v)) u = D (unitChar x,u) := by
    have hdiff := (hsmooth.contDiffAt (hO.mem_nhds hu)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun v : ℝ => (unitChar x,v)) e u := (hasDerivAt_const u (unitChar x)).prodMk (hasDerivAt_id u)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hline).deriv
  have hDslice : deriv (fun v : ℝ => D (unitChar x,v)) t = D₂ (unitChar x,t) := by
    have hdiff := (hD.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun v : ℝ => (unitChar x,v)) e t := (hasDerivAt_const t (unitChar x)).prodMk (hasDerivAt_id t)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hsec : deriv (deriv (fun u : ℝ => M (unitChar x,u))) t = D₂ (unitChar x,t) := by
    rw [← hDslice]
    apply Filter.EventuallyEq.deriv_eq
    have hc : Continuous (fun u : ℝ => (unitChar x,u)) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt (hO.mem_nhds hpO)] with u hu
    exact hslice u hu
  rw [hpoint t, show (fun u : ℝ => multiplier X β hβ x (u : Ransford.Support.Angle)) =
      (fun u : ℝ => M (unitChar x,u)) from funext hpoint, hsec]
  exact ⟨(hB _ hpK).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hB₂ _ hpK).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

end Ransford.Manuscript
#print axioms Ransford.Manuscript.multiplier_factor
#print axioms Ransford.Manuscript.multiplier_uniform_C2
