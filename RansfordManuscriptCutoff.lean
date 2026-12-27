import RansfordManuscriptFourier

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000
set_option linter.unusedTactic false

def testProd {ι : Type*} (s : Finset ι) (f : ι → Test) : Test where
  f := fun x => ∏ j ∈ s, f j x
  cont := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact continuous_const
    | insert j s hj ih =>
      simpa [Finset.prod_insert hj] using! (f j).cont.mul ih
  smooth := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact contDiff_const
    | insert j s hj ih =>
      simpa [Finset.prod_insert hj] using! (f j).smooth.mul ih

@[simp] theorem testProd_apply {ι : Type*} (s : Finset ι) (f : ι → Test) (x : Ransford.Support.Angle) :
    testProd s f x = ∏ j ∈ s, f j x := rfl

/-- Smooth cutoff supported in U and identically one on an open
neighborhood of the arbitrary compact set X, exactly as in Corollary 1.2. -/
theorem compact_cutoff (X U : Set Ransford.Support.Angle) (hX : IsCompact X) (hU : IsOpen U) (hsub : X ⊆ U) :
    ∃ χ : Test, tsupport χ ⊆ U ∧ ∃ W : Set Ransford.Support.Angle,
      IsOpen W ∧ X ⊆ W ∧ ∀ y ∈ W, χ y = 1 := by
  classical
  have hlocal (x : X) : ∃ (r : ℝ) (hr : 0 < r), tsupport (bumpTest x r hr) ⊆ U := by
    let f : Ransford.Support.Angle → ℂ := unitChar
    have hf : Continuous f := unitChar.cont
    have hcl : IsClosed (f '' Uᶜ) := (hU.isClosed_compl.isCompact.image hf).isClosed
    have hx : f x ∈ (f '' Uᶜ)ᶜ := by
      rintro ⟨y,hy,h⟩
      exact hy (unitChar_injective h ▸ hsub x.2)
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (f x) hx
    refine ⟨r,hr,?_⟩
    intro y hy
    have hyb := closedBall_subset_ball (by linarith : r/2 < r) (bumpTest_support x r hr hy)
    by_contra hn
    exact (hb hyb) ⟨y,hn,rfl⟩
  choose r hr hs using hlocal
  let χ : X → Test := fun x => bumpTest x (r x) (hr x)
  let V : X → Set Ransford.Support.Angle := fun x => interior {y | χ x y = 1}
  have hV (x : X) : IsOpen (V x) := isOpen_interior
  have hcov : X ⊆ ⋃ x : X, V x := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    exact mem_interior_iff_mem_nhds.mpr (bumpTest_one_near x (r ⟨x,hx⟩) (hr ⟨x,hx⟩))
  obtain ⟨s, hcover⟩ := hX.elim_finite_subcover V hV hcov
  let χ' := testSub testOne (testProd s (fun j => testSub testOne (χ j)))
  have hclosed : IsClosed (⋃ j ∈ s, tsupport (χ j)) := s.finite_toSet.isClosed_biUnion (fun j _ => isClosed_closure)
  refine ⟨χ', ?_, ⋃ j ∈ s, V j, isOpen_biUnion (fun j _ => hV j), hcover, ?_⟩
  · have hsup : Function.support χ' ⊆ ⋃ j ∈ s, tsupport (χ j) := by
      intro y hy
      by_contra hn
      apply hy
      simp only [χ', testSub_apply, testOne_apply, testProd_apply]
      rw [show (∏ j ∈ s, (1 - χ j y)) = 1 by
        apply Finset.prod_eq_one
        intro j hj
        have hnot : y ∉ tsupport (χ j) := fun h => hn (mem_iUnion₂.mpr ⟨j,hj,h⟩)
        rw [image_eq_zero_of_notMem_tsupport hnot,sub_zero]]
      simp
    refine (closure_minimal hsup hclosed).trans ?_
    intro y hy
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
    exact hs j h
  · intro y hy
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
    have hχ : χ j y = 1 := interior_subset h
    simp only [χ', testSub_apply, testOne_apply, testProd_apply]
    rw [Finset.prod_eq_zero hj (by rw [hχ, sub_self]), sub_zero]

/-- The actual radial boundary value in the angular circle model. -/
def circleBoundary (a : ℕ → ℂ) (x : Ransford.Support.Angle) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t => F a 0 (radialCircle t x))

theorem radial_tendsto (x : Ransford.Support.Angle) :
    Tendsto (fun t : ℝ => radialCircle t x) (𝓝[>] 0) (𝓝 (ζ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [radialCircle_uniform_tendsto ε hε] with t ht
  exact ht x

theorem circleBoundary_eq (a : ℕ → ℂ) (x : Ransford.Support.Angle)
    (W : Set ℂ) (H : ℂ → ℂ) (hW : IsOpen W) (hx : ζ x ∈ W)
    (hH : ContinuousOn H W) (ha : ∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z) :
    circleBoundary a x = H (ζ x) := by
  have hlim := (hH.continuousAt (hW.mem_nhds hx)).tendsto.comp (radial_tendsto x)
  have hlim' : Tendsto (fun t : ℝ => F a 0 (radialCircle t x)) (𝓝[>] 0) (𝓝 (H (ζ x))) := by
    apply hlim.congr'
    filter_upwards [(radial_tendsto x).eventually (hW.mem_nhds hx),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
    exact ha _ ht (by rw [radialCircle_norm, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr ht0)
  exact hlim'.limUnder_eq

/-- Local analyticity of f gives the smooth function χf in the manuscript
for every cutoff whose support is contained in the regular set. -/
def cutoffBoundaryTest (a : ℕ → ℂ) (χ : Test)
    (hreg : ∀ x ∈ tsupport χ, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) : Test where
  f := fun x => χ x * circleBoundary a x
  cont := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hreg x hx
      have hζ : Continuous ζ := (AddCircle.fourier (T := 2*Real.pi) 1).continuous
      apply (χ.cont.continuousAt.mul ((hH.continuousOn.continuousAt (hW.mem_nhds hxW)).comp hζ.continuousAt)).congr_of_eventuallyEq
      filter_upwards [hζ.continuousAt (hW.mem_nhds hxW)] with y hy
      change χ y * circleBoundary a y = χ y * H (ζ y)
      rw [circleBoundary_eq a y W H hW hy hH.continuousOn hagree]
    · have hz : ContinuousAt (fun _ : Ransford.Support.Angle => (0 : ℂ)) x := continuousAt_const
      apply hz.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      change χ y * circleBoundary a y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro t
    let x : Ransford.Support.Angle := (t : Ransford.Support.Angle)
    have hcoe : Continuous (fun u : ℝ => (u : Ransford.Support.Angle)) := AddCircle.continuous_mk' _
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hreg x hx
      have hHd : ContDiffAt ℂ 2 H (ζ x) := (hH.contDiffOn hW).contDiffAt (hW.mem_nhds hxW)
      have hHr : ContDiffAt ℝ 2 H (ζ x) := hHd.restrict_scalars ℝ
      have hZ : ContDiff ℝ 2 (fun u : ℝ => ζ (u : Ransford.Support.Angle)) := unitChar.smooth
      have h : ContDiffAt ℝ 2 (fun u : ℝ => χ (u : Ransford.Support.Angle)*H (ζ (u : Ransford.Support.Angle))) t :=
        χ.smooth.contDiffAt.mul (hHr.comp t hZ.contDiffAt)
      apply h.congr_of_eventuallyEq
      filter_upwards [hZ.continuous.continuousAt (hW.mem_nhds hxW)] with u hu
      change χ (u : Ransford.Support.Angle)*circleBoundary a (u : Ransford.Support.Angle) = χ (u : Ransford.Support.Angle)*H (ζ (u : Ransford.Support.Angle))
      rw [circleBoundary_eq a _ W H hW hu hH.continuousOn hagree]
    · have h : ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℂ)) t := contDiffAt_const
      apply h.congr_of_eventuallyEq
      filter_upwards [hcoe.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hx)] with u hu
      change χ (u : Ransford.Support.Angle) * circleBoundary a (u : Ransford.Support.Angle) = 0
      rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]

@[simp] theorem cutoffBoundaryTest_apply (a : ℕ → ℂ) (χ : Test)
    (hreg : ∀ x ∈ tsupport χ, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (x : Ransford.Support.Angle) :
    cutoffBoundaryTest a χ hreg x = χ x * circleBoundary a x := rfl

/-- Uniform radial convergence of a regular cutoff of U. Local uniform
limits are patched using compactness of the entire angular circle. -/
theorem cutoff_radial_unif (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (χ : Test)
    (hreg : ∀ x ∈ tsupport χ, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    TendstoUniformlyOn (fun t x => RansfordFourier.poissonSeries (extendCoeffs a) t x * χ x)
      (cutoffBoundaryTest a χ hreg) (𝓝[>] (0 : ℝ)) (univ : Set Ransford.Support.Angle) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hreg x hx
    have hopen : IsOpen (ζ ⁻¹' W) := hW.preimage unitChar.cont
    obtain ⟨β,hβ,V,hV,hxV,hβone⟩ := compact_cutoff {x} (ζ ⁻¹' W)
      isCompact_singleton hopen (by simpa using hxW)
    obtain ⟨g,hg⟩ := locally_regular_product a C ha W hW H hH.continuousOn hagree β hβ
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn χ.cont.continuousOn
    let M := max B 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have heq (y : Ransford.Support.Angle) (hy : y ∈ V) : g y = circleBoundary a y := by
      have hlim : Tendsto (fun t : ℝ => F a 0 (radialCircle t y)) (𝓝[>] 0) (𝓝 (g y)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hg δ hδ, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
        have h := ht y
        rw [poisson_original_radial a C ha t ht0, hβone y hy, mul_one] at h
        rw [dist_eq_norm]
        exact h
      exact hlim.limUnder_eq.symm
    refine ⟨V,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hxV (mem_singleton x))),?_⟩
    filter_upwards [hg (ε/M) (div_pos hε hM)] with t ht y hy
    have h := ht y
    rw [hβone y hy,mul_one,heq y hy] at h
    rw [dist_comm,dist_eq_norm,cutoffBoundaryTest_apply]
    have hform : RansfordFourier.poissonSeries (extendCoeffs a) t y * χ y -
        χ y * circleBoundary a y =
        (RansfordFourier.poissonSeries (extendCoeffs a) t y-circleBoundary a y)*χ y := by ring
    rw [hform,norm_mul]
    calc
      _ ≤ ‖RansfordFourier.poissonSeries (extendCoeffs a) t y-circleBoundary a y‖*M :=
        mul_le_mul_of_nonneg_left ((hB y (mem_univ y)).trans (le_max_left _ _)) (norm_nonneg _)
      _ < (ε/M)*M := mul_lt_mul_of_pos_right h hM
      _ = ε := div_mul_cancel₀ _ hM.ne'
  · refine ⟨(tsupport χ)ᶜ,mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx),?_⟩
    filter_upwards [] with t y hy
    rw [cutoffBoundaryTest_apply, image_eq_zero_of_notMem_tsupport hy,zero_mul,mul_zero,dist_self]
    exact hε

/-- The smooth product χU really is χ times the boundary distribution.
This identifies every Fourier coefficient by the distributional pairing. -/
theorem cutoff_pair_agreement (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (χ : Test)
    (hreg : ∀ x ∈ tsupport χ, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (φ : Test) :
    pairing (extendCoeffs a) (testMul χ φ) =
      pairing (AddCircle.fourierCoeff (cutoffBoundaryTest a χ hreg)) φ := by
  let g := cutoffBoundaryTest a χ hreg
  have h := cutoff_radial_unif a C ha χ hreg
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn φ.cont.continuousOn
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hunif : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : Ransford.Support.Angle,
      ‖RansfordFourier.poissonSeries (extendCoeffs a) t x * testMul χ φ x - (testMul g φ) x‖ < ε := by
    intro ε hε
    filter_upwards [h (ε/M) (div_pos hε hM)] with t ht x
    have hx := ht x (mem_univ x)
    rw [dist_comm,dist_eq_norm] at hx
    change ‖RansfordFourier.poissonSeries (extendCoeffs a) t x * (χ x * φ x) - g x * φ x‖ < ε
    rw [← mul_assoc, ← sub_mul, norm_mul]
    calc
      _ ≤ ‖RansfordFourier.poissonSeries (extendCoeffs a) t x * χ x-g x‖*M :=
        mul_le_mul_of_nonneg_left ((hB x (mem_univ x)).trans (le_max_left _ _)) (norm_nonneg _)
      _ < (ε/M)*M := mul_lt_mul_of_pos_right hx hM
      _ = ε := div_mul_cancel₀ _ hM.ne'
  change RansfordFourier.circlePair (extendCoeffs a) (testMul χ φ) =
    RansfordFourier.circlePair (AddCircle.fourierCoeff g) φ
  rw [RansfordFourier.circlePair_local_agreement _ C (extend_bound a C ha)
      (testMul χ φ) (testMul g φ) (testMul χ φ).cont (testMul g φ).cont
      (test_summable _) hunif]
  have he : RansfordFourier.circlePair (AddCircle.fourierCoeff g) φ =
      ∫ x : Ransford.Support.Angle, (∑' k : ℤ, AddCircle.fourierCoeff g k * AddCircle.fourier k x) * φ x ∂AddCircle.haarAddCircle :=
    RansfordFourier.circlePair_integral_series _ _ (coef_summable g) φ.cont
  rw [he]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Fourier_recover g x]
  rfl

end Ransford.Manuscript
#print axioms Ransford.Manuscript.compact_cutoff

#print axioms Ransford.Manuscript.circleBoundary_eq
#print axioms Ransford.Manuscript.cutoffBoundaryTest

#print axioms Ransford.Manuscript.cutoff_radial_unif
#print axioms Ransford.Manuscript.cutoff_pair_agreement
