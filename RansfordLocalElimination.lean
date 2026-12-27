import RansfordActualJump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set Filter MeasureTheory Metric Complex
open scoped Topology
namespace Ransford.Analytic
open Ransford.Shift Ransford.Support Ransford.Jump
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The Poisson weak limit is the actual real radial-jump integral over
one period with the normalized Haar factor. -/
theorem circlePair_radial_jump_limit (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (φ : Test) (s : ℝ) :
    Tendsto (fun t : ℝ => ((2*Real.pi)⁻¹ : ℝ) • ∫ x in Ioc s (s+2*Real.pi),
      (rightF b (radial t x) + rightP b (radial (-t) x)) * φ (x : Angle))
      (𝓝[>] (0 : ℝ)) (𝓝 (pairing b φ)) := by
  have h := RansfordFourier.poissonSeries_weak_limit b C hb φ φ.cont (test_summable φ)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [AddCircle.integral_haarAddCircle]
  congr 1
  rw [← AddCircle.integral_preimage (2*Real.pi) s]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change RansfordFourier.poissonSeries b t (x : Angle) * φ (x : Angle) = _
  rw [Ransford.Analytic.poisson_eq_right_jump b C hb t ht]
  simp only [radialCircle_coe]

/-- The actual support pairing is zero once the local boundedness and
off-set continuation conditions of the Riesz step have been supplied.
All graph traces and shift cancellation are already discharged here. -/
theorem local_support_pair_zero
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (A : Set ℝ) (hA : IsClosed A) (hne : A.Nonempty)
    (hpartial : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (φ : Test) (s : ℝ)
    (hbound : ∀ t > 0, ∀ x ∈ Ioc s (s+2*Real.pi), φ (x : Angle) ≠ 0 →
      ‖rightF b (radial t x) + rightP b (radial (-t) x)‖ ≤ B)
    (hoff : ∀ x ∈ Ioc s (s+2*Real.pi), x ∉ A → φ (x : Angle) ≠ 0 →
      Tendsto (fun t : ℝ => rightF b (radial t x) + rightP b (radial (-t) x))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    pairing b φ = 0 := by
  let ψ := (Ioc s (s+2*Real.pi)).indicator (fun x : ℝ => φ (x : Angle))
  have hψ : Integrable ψ := by
    have hcont : Continuous (fun x : ℝ => φ (x : Angle)) := φ.smooth.continuous
    have hi : IntegrableOn (fun x : ℝ => φ (x : Angle)) (Ioc s (s+2*Real.pi)) :=
      hcont.integrableOn_Ioc
    exact (integrable_indicator_iff measurableSet_Ioc).2 hi
  let D := fun t x : ℝ => rightF b (radial t x) + rightP b (radial (-t) x)
  have hDb (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : ψ x ≠ 0) : ‖D t x‖ ≤ B := by
    have hI : x ∈ Ioc s (s+2*Real.pi) := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hbound t ht x hI (fun h => hx (by simpa [ψ,hI] using h))
  have hDoff (x : ℝ) (hxA : x ∉ A) (hx : ψ x ≠ 0) : Tendsto (fun t => D t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hI : x ∈ Ioc s (s+2*Real.pi) := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hoff x hI hxA (fun h => hx (by simpa [ψ,hI] using h))
  have htrace := actual_right_jump_zero_on_A a b C M hM ha hb ns hns hlim A hA hne hpartial ψ hψ
  have hDm (t : ℝ) (ht : 0 < t) : Measurable (D t) := by
    have hF : Continuous (fun x : ℝ => rightF b (radial t x)) := by
      apply (rightF_hol b C hb).continuousOn.comp_continuous (by unfold radial; fun_prop)
      intro x
      rw [mem_ball, dist_zero_right, radial_norm, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr ht
    have hP : Continuous (fun x : ℝ => rightP b (radial (-t) x)) := by
      apply (rightP_hol b C hb).continuousOn.comp_continuous (by unfold radial; fun_prop)
      intro x
      change 1 < ‖radial (-t) x‖
      rw [radial_norm, neg_neg, Real.one_lt_exp_iff]
      exact ht
    exact (hF.add hP).measurable
  have hlocal := local_pair_vanish A hA.measurableSet D ψ hψ B hB hDm hDb hDoff htrace
  have hnorm := hlocal.const_smul ((2*Real.pi)⁻¹ : ℝ)
  have he (t : ℝ) : (∫ x, ψ x * D t x) =
    ∫ x in Ioc s (s+2*Real.pi), D t x * φ (x : Angle) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ioc s (s+2*Real.pi)
    · change (Ioc s (s+2*Real.pi)).indicator (fun x => φ (x : Angle)) x * D t x =
          (Ioc s (s+2*Real.pi)).indicator (fun x => D t x * φ (x : Angle)) x
      rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm]
    · change (Ioc s (s+2*Real.pi)).indicator (fun x => φ (x : Angle)) x * D t x =
          (Ioc s (s+2*Real.pi)).indicator (fun x => D t x * φ (x : Angle)) x
      simp [indicator_of_notMem hx]
  have hzero : Tendsto (fun t : ℝ => ((2*Real.pi)⁻¹ : ℝ) • ∫ x in Ioc s (s+2*Real.pi),
      (rightF b (radial t x) + rightP b (radial (-t) x)) * φ (x : Angle))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [he, D, smul_zero] using hnorm
  exact tendsto_nhds_unique (circlePair_radial_jump_limit b C hb φ s) hzero

end Ransford.Analytic

#print axioms Ransford.Analytic.circlePair_radial_jump_limit
#print axioms Ransford.Analytic.local_support_pair_zero
