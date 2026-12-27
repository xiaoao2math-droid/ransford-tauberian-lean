import RansfordManuscriptMultiplier

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem pairing_coeff_sub (b c : ℤ → ℂ) (B C : ℝ) (hb : ∀ k, ‖b k‖ ≤ B)
    (hc : ∀ k, ‖c k‖ ≤ C) (φ : Test) :
    pairing (fun k => b k - c k) φ = pairing b φ - pairing c φ := by
  unfold pairing RansfordFourier.circlePair RansfordFourier.coeffPair
  simp_rw [sub_mul]
  exact (RansfordFourier.coeffPair_summable b _ B hb (test_summable φ)).tsum_sub
    (RansfordFourier.coeffPair_summable c _ C hc (test_summable φ))

/-- Fourier-cutoff proof of the Fatou--Riesz assertion, with every
cutoff, multiplier and estimate constructed exactly as in the manuscript. -/
theorem fatou_riesz_fourier_cutoff (a : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 0))
    (E : Set Ransford.Support.Angle) (hE : IsClosed E)
    (hregular : ∀ x ∉ E, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (I : Set Ransford.Support.Angle) (hI : IsCompact I) (hIE : I ⊆ Eᶜ) :
    TendstoUniformlyOn (fun N x => Ransford.partialSum a (N+1) (ζ x))
      (circleBoundary a) atTop I := by
  classical
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  have hCb (k : ℕ) : ‖a k‖ ≤ C := hC _ ⟨k,rfl⟩
  obtain ⟨χ,hχ,W,hW,hIW,hχone⟩ := compact_cutoff I Eᶜ hI hE.isOpen_compl hIE
  have hreg : ∀ x ∈ tsupport χ, ∃ U : Set ℂ, ∃ H : ℂ → ℂ, IsOpen U ∧ ζ x ∈ U ∧
      DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖z‖ < 1 → H z = F a 0 z) :=
    fun x hx => hregular x (hχ hx)
  let g := cutoffBoundaryTest a χ hreg
  let V : ℤ → ℂ := fun k => extendCoeffs a k - AddCircle.fourierCoeff g k
  have hGzero : Tendsto (AddCircle.fourierCoeff g) cofinite (𝓝 0) :=
    RansfordFourier.circleCoeff_decay ⟨g,g.cont⟩
  obtain ⟨D,hD⟩ := (Metric.isBounded_range_of_tendsto_cofinite hGzero).exists_norm_le
  have hDb (k : ℤ) : ‖AddCircle.fourierCoeff g k‖ ≤ D := hD _ ⟨k,rfl⟩
  have hVzero : Tendsto V cofinite (𝓝 0) := by
    simpa [V] using (extended_coeff_decay a ha).sub hGzero
  have hVb (k : ℤ) : ‖V k‖ ≤ C+D :=
    (norm_sub_le _ _).trans (add_le_add (extend_bound a C hCb _) (hDb _))
  have hVW : Disjoint W (support V) := by
    apply Distribution.IsVanishingOn.disjoint_dsupport _ hW
    intro φ hφ
    have he : testMul χ φ = φ := by
      apply DFunLike.ext
      intro y
      change χ y * φ y = φ y
      by_cases hy : y ∈ tsupport φ
      · rw [hχone y (hφ hy),one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    rw [show pairing V φ = pairing (extendCoeffs a) φ - pairing (AddCircle.fourierCoeff g) φ from
      pairing_coeff_sub _ _ C D (extend_bound a C hCb) hDb φ]
    have hp := cutoff_pair_agreement a C hCb χ hreg φ
    rw [he] at hp
    exact sub_eq_zero.mpr hp
  obtain ⟨β,hβ,U,hU,hIU,hβone⟩ := compact_cutoff I W hI hW hIW
  let η := testSub testOne β
  have hη (φ : Test) : pairing V (testMul η φ) = pairing V φ :=
    cutoff_pairing V (C+D) hVb β φ (hVW.mono_left hβ)
  have hβnear (x : Ransford.Support.Angle) (hx : x ∈ I) : ∀ᶠ y in 𝓝 x, β y = 1 := by
    have ht : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds (hIU hx)
    exact ht.mono (fun y hy => hβone y hy)
  let m := multiplier I β hβnear
  obtain ⟨B,hB,hbounds⟩ := multiplier_uniform_C2 I hI β hβnear
  have hmFourier (x : Ransford.Support.Angle) (hx : x ∈ I) (k : ℤ) :
      ‖AddCircle.fourierCoeff (m x) k‖ ≤ 2*B/(1+(k : ℝ)^2) :=
    test_quadratic_bound (m x) B hB (fun t ht => (hbounds x hx t ht).1)
      (fun t ht => (hbounds x hx t ht).2) k
  have hconv := uniform_convolution_decay V (C+D) hVb hVzero
    (fun k => 2*B/(1+(k : ℝ)^2)) (quadratic_envelope_summable B hB)
    (fun k => by positivity) I m hmFourier
  have hlim : TendstoUniformlyOn (symSums V) (fun _ => 0) atTop I :=
    singular_sums_zero V (C+D) hVb I η m hη
      (fun x hx y => multiplier_factor I β hβnear x hx y) hconv
  have h := cutoff_conclusion a g I hlim
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have hg : g x = circleBoundary a x := by
    rw [show g x = χ x * circleBoundary a x from rfl,
      hχone x (hIW hx), one_mul]
  rw [← hg]
  exact hn x hx

end Ransford.Manuscript
#print axioms Ransford.Manuscript.pairing_coeff_sub
#print axioms Ransford.Manuscript.fatou_riesz_fourier_cutoff
