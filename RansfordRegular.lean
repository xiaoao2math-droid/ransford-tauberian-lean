import RansfordCircleJump
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Metric Topology MeasureTheory Complex
open scoped Topology
namespace Ransford.Analytic
open Ransford.Support
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable def ζ : Angle → ℂ := AddCircle.fourier 1

theorem radialCircle_dist (t : ℝ) (x : Angle) :
    dist (radialCircle t x) (ζ x) = |Real.exp (-t)-1| := by
  rw [dist_eq_norm, radialCircle, ζ]
  have he : (Real.exp (-t) : ℂ) * AddCircle.fourier 1 x - AddCircle.fourier 1 x =
      ((Real.exp (-t)-1 : ℝ) : ℂ) * AddCircle.fourier 1 x := by push_cast; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn : ‖AddCircle.fourier (T := 2*Real.pi) 1 x‖ = 1 := Circle.norm_coe _
  rw [hn, mul_one]

theorem radialCircle_uniform_tendsto : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ x : Angle, dist (radialCircle t x) (ζ x) < ε := by
  intro ε hε
  have h : Tendsto (fun t : ℝ => |Real.exp (-t)-1|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |Real.exp (-t)-1|) := by fun_prop
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with t ht x
  rwa [dist_zero_right, Real.norm_eq_abs, abs_abs, ← radialCircle_dist t x] at ht

/-- If the original Taylor function has a continuous extension on a
neighborhood of the tested arc, it gives the uniform radial product
limit needed for the distributional right-limit vanishing argument. -/
theorem locally_regular_product (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C)
    (W : Set ℂ) (hW : IsOpen W) (H : ℂ → ℂ) (hH : ContinuousOn H W)
    (hagree : ∀ z ∈ W, ‖z‖ < 1 → H z = Ransford.Shift.F a 0 z)
    (φ : Test) (hs : tsupport φ ⊆ ζ ⁻¹' W) :
    ∃ g : C(Angle, ℂ), ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : Angle,
      ‖RansfordFourier.poissonSeries (extendCoeffs a) t x * φ x - g x‖ < ε := by
  classical
  have hζ : Continuous ζ := (AddCircle.fourier (T := 2*Real.pi) 1).continuous
  let g : Angle → ℂ := fun x => if ζ x ∈ W then H (ζ x) * φ x else 0
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ζ x ∈ W
    · have hcon := ((hH.continuousAt (hW.mem_nhds hx)).comp hζ.continuousAt).mul φ.cont.continuousAt
      apply hcon.congr_of_eventuallyEq
      filter_upwards [hζ.continuousAt (hW.mem_nhds hx)] with y hy
      have hy' : ζ y ∈ W := hy
      change g y = H (ζ y) * φ y
      simp [g, hy']
    · have hxs : x ∉ tsupport φ := fun h => hx (hs h)
      have hEV : ∀ᶠ y in 𝓝 x, y ∈ (tsupport φ)ᶜ := isClosed_closure.isOpen_compl.mem_nhds hxs
      have hzeroAt : ContinuousAt (fun _ : Angle => (0 : ℂ)) x := continuousAt_const
      apply hzeroAt.congr_of_eventuallyEq
      filter_upwards [hEV] with y hy
      have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      by_cases hyW : ζ y ∈ W <;> simp [g, hyW, hzero]
  refine ⟨⟨g,hg⟩, ?_⟩
  intro ε hε
  let K : Set ℂ := ζ '' tsupport φ
  have hK : IsCompact K := isClosed_closure.isCompact.image hζ
  have hKW : K ⊆ W := by
    rintro y ⟨x,hx,rfl⟩
    exact hs hx
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn φ.cont.continuousOn
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hUC := (Metric.uniformContinuousOn_iff.mp
    (hKδ.uniformContinuousOn_of_continuous (hH.mono hδW))) (ε/M) (div_pos hε hM)
  obtain ⟨η,hη,hηH⟩ := hUC
  have hm : 0 < min δ η := lt_min hδ hη
  filter_upwards [radialCircle_uniform_tendsto (min δ η) hm,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht₀ x
  by_cases hx : x ∈ tsupport φ
  · have hxK : ζ x ∈ K := ⟨x,hx,rfl⟩
    have hxKδ : ζ x ∈ cthickening δ K := self_subset_cthickening K hxK
    have hradKδ : radialCircle t x ∈ cthickening δ K :=
      mem_cthickening_of_dist_le _ _ _ _ hxK ((ht x).le.trans (min_le_left _ _))
    have hdist : dist (radialCircle t x) (ζ x) < η := (ht x).trans_le (min_le_right _ _)
    have hHdist := hηH _ hradKδ _ hxKδ hdist
    have hz : ‖radialCircle t x‖ < 1 := by
      rw [radialCircle_norm, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr ht₀
    rw [poisson_original_radial a C ha t ht₀, ← hagree _ (hδW hradKδ) hz]
    change ‖H (radialCircle t x) * φ x - g x‖ < ε
    rw [show g x = H (ζ x) * φ x by simp [g, hKW hxK], ← sub_mul, norm_mul]
    rw [dist_eq_norm] at hHdist
    calc
      _ ≤ ‖H (radialCircle t x) - H (ζ x)‖ * M :=
        mul_le_mul_of_nonneg_left ((hB x (mem_univ x)).trans (le_max_left _ _)) (norm_nonneg _)
      _ < (ε/M)*M := mul_lt_mul_of_pos_right hHdist hM
      _ = ε := div_mul_cancel₀ _ hM.ne'
  · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    change ‖_ * φ x - g x‖ < ε
    have hg0 : g x = 0 := by by_cases h : ζ x ∈ W <;> simp [g,h,hφ0]
    simp [hφ0,hg0,hε]

/-- The genuine nonempty C² distributional support of a nonzero right
limit is disjoint from every regular arc of the original Taylor function. -/
theorem right_support_not_regular (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (W : Set ℂ) (hW : IsOpen W) (H : ℂ → ℂ) (hH : ContinuousOn H W)
    (hagree : ∀ z ∈ W, ‖z‖ < 1 → H z = Ransford.Shift.F a 0 z) :
    Disjoint (ζ ⁻¹' W) (support b) := by
  have hζ : Continuous ζ := (AddCircle.fourier (T := 2*Real.pi) 1).continuous
  have hU : IsOpen (ζ ⁻¹' W) := hW.preimage hζ
  apply Distribution.IsVanishingOn.disjoint_dsupport _ hU
  intro φ hφ
  obtain ⟨g,hg⟩ := locally_regular_product a C ha W hW H hH hagree φ hφ
  exact RansfordFourier.rightLimit_vanish_uniform
    (extendCoeffs a) b ns C (extend_bound a C ha)
    ((tendsto_natCast_atTop_atTop.comp hns).mono_right atTop_le_cofinite)
    hlim φ φ.cont (test_summable φ) g hg

end Ransford.Analytic

#print axioms Ransford.Analytic.radialCircle_dist
#print axioms Ransford.Analytic.radialCircle_uniform_tendsto
#print axioms Ransford.Analytic.locally_regular_product
#print axioms Ransford.Analytic.right_support_not_regular
