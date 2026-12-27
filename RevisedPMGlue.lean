import RevisedCorollary

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000

theorem localPF_to_PM (a : ℕ → ℂ) (V : Set Ransford.Support.Angle) (h : LocalPFBoundary a V) :
    LocalPMBoundary a V := by
  obtain ⟨g,hg,hd⟩ := h
  refine ⟨g,hg,fun φ hφ hs => ?_⟩
  have hb := Metric.isBounded_range_of_tendsto_cofinite (hd φ hφ hs)
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hb
  exact ⟨M,fun n => hM _ (mem_range_self n)⟩

theorem smooth_positive_cutoff (V : Set Ransford.Support.Angle) (hV : IsOpen V) (x : Ransford.Support.Angle) (hx : x ∈ V) :
    ∃ χ : Test, SmoothTest χ ∧ tsupport χ ⊆ V ∧ χ x = 1 ∧ ∀ y, 0 ≤ (χ y).re := by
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
  refine ⟨χ,smoothTest_bump x r hr,hs,?_,?_⟩
  · exact (bumpTest_one_near x r hr).self_of_nhds
  · intro y
    change 0 ≤ ((circleBump x r hr) (unitChar y) : ℝ)
    exact (circleBump x r hr).nonneg

theorem smoothTest_sum {ι : Type*} (s : Finset ι) (χ : ι → Test)
    (hχ : ∀ i ∈ s, SmoothTest (χ i)) : SmoothTest (testSum s χ) := by
  unfold SmoothTest
  simp only [testSum_apply]
  exact ContDiff.sum fun i hi => hχ i hi

/-- Finite smooth partition of unity implies a global bound for the
Fourier coefficients; radial limits are used before any a priori bound. -/
theorem localPM_cover_bounded (a : ℕ → ℂ) (ha : TaylorInside a)
    (h : ∀ x : Ransford.Support.Angle, ∃ V : Set Ransford.Support.Angle, IsOpen V ∧ x ∈ V ∧ LocalPMBoundary a V) :
    ∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M := by
  classical
  choose V hV hxV hpm using h
  choose g hg hbound using hpm
  have hloc (x : Ransford.Support.Angle) := smooth_positive_cutoff (V x) (hV x) x (hxV x)
  choose χ hχ hsχ hχone hpos using hloc
  let W : Ransford.Support.Angle → Set Ransford.Support.Angle := fun x => {y | 0 < (χ x y).re}
  have hW (x : Ransford.Support.Angle) : IsOpen (W x) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (χ x).cont)
  have hcover : (univ : Set Ransford.Support.Angle) ⊆ ⋃ x, W x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,by simp [W,hχone x]⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W hW hcover
  let σ := testSum s χ
  have hσr (x : Ransford.Support.Angle) : 0 < (σ x).re := by
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    change 0 < (∑ j ∈ s, χ j x).re
    rw [Complex.re_sum]
    exact Finset.sum_pos' (fun j _ => hpos j x) ⟨i,hi,hix⟩
  have hσ (x : Ransford.Support.Angle) : σ x ≠ 0 := by
    intro he
    have hp := hσr x
    rw [he,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  let ρ := fun i => testDiv (χ i) σ hσ
  have hρ (i : Ransford.Support.Angle) : SmoothTest (ρ i) := by
    unfold SmoothTest
    change ContDiff ℝ ∞ (fun x : ℝ => χ i (x : Ransford.Support.Angle) / σ (x : Ransford.Support.Angle))
    have h1 : ContDiff ℝ ∞ (fun x : ℝ => χ i (x : Ransford.Support.Angle)) := hχ i
    have h2 : ContDiff ℝ ∞ (fun x : ℝ => σ (x : Ransford.Support.Angle)) := smoothTest_sum s χ (fun j _ => hχ j)
    simpa only [div_eq_mul_inv, Pi.inv_apply] using h1.mul (h2.inv (fun x : ℝ => hσ (x : Ransford.Support.Angle)))
  have hρs (i : Ransford.Support.Angle) : tsupport (ρ i) ⊆ V i := by
    apply Subset.trans _ (hsχ i)
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [ρ,hzero])
  have hsum (n : ℤ) : testSum s (fun i => testMul (testMonomial (-n)) (ρ i)) = testMonomial (-n) := by
    apply DFunLike.ext
    intro x
    simp only [testSum_apply,testMul_apply,ρ,testDiv_apply]
    rw [← Finset.mul_sum,← Finset.sum_div]
    change testMonomial (-n) x * (σ x / σ x) = testMonomial (-n) x
    rw [div_self (hσ x),mul_one]
  choose M hM using fun i => hbound i (ρ i) (hρ i) (hρs i)
  refine ⟨∑ i ∈ s, M i,fun n => ?_⟩
  let φ := fun i => testMul (testMonomial (-(n : ℤ))) (ρ i)
  have hlim (i : Ransford.Support.Angle) : Tendsto (fun t : ℝ => pairing (radialCoeffs a t) (φ i)) (𝓝[>] (0 : ℝ)) (𝓝 (g i (φ i))) :=
    hg i _ (smoothTest_mul _ _ (smoothTest_monomial _) (hρ i))
      ((tsupport_mul_subset_right (f := testMonomial (-(n : ℤ))) (g := ρ i)).trans (hρs i))
  have he (t : ℝ) (ht : 0 < t) : radialCoeffs a t (n : ℤ) = ∑ i ∈ s, pairing (radialCoeffs a t) (φ i) := by
    let C := ∑' k : ℤ, ‖radialCoeffs a t k‖
    have hb (k : ℤ) : ‖radialCoeffs a t k‖ ≤ C :=
      (radialCoeffs_norm_summable a ha t ht).le_tsum k (fun _ _ => norm_nonneg _)
    rw [← pairing_sum s φ _ C hb,show testSum s φ = testMonomial (-(n : ℤ)) from hsum (n : ℤ),pairing_monomial]
  have hrad : Tendsto (fun t : ℝ => radialCoeffs a t (n : ℤ)) (𝓝[>] (0 : ℝ)) (𝓝 (a n)) := by
    simp_rw [radialCoeffs_pos]
    have hc : Continuous (fun t : ℝ => (Real.exp (-t) : ℂ)^n * a n) := by fun_prop
    have hct : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)^n * a n) 0 := hc.continuousAt
    simpa using hct.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hsumlim : Tendsto (fun t : ℝ => ∑ i ∈ s, pairing (radialCoeffs a t) (φ i))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, g i (φ i))) :=
    tendsto_finsetSum _ (fun i _ => hlim i)
  have hsame : a n = ∑ i ∈ s, g i (φ i) := by
    apply tendsto_nhds_unique hrad
    apply hsumlim.congr' 
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  rw [hsame]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hM i (n : ℤ))

end Ransford.Manuscript
#print axioms Ransford.Manuscript.localPM_cover_bounded
