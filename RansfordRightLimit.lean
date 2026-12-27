import RansfordAnalytic
import RansfordShift

/-!
# Actual right-limit Taylor and exterior Laurent functions
-/
open Set Filter Metric Complex
open scoped Topology
namespace Ransford.Analytic
open Ransford.Shift

noncomputable def extendCoeffs (a : ℕ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then a k.toNat else 0

noncomputable def positiveCoeffs (b : ℤ → ℂ) (k : ℕ) : ℂ := b (k : ℤ)
noncomputable def negativeCoeffs (b : ℤ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else b (-(k : ℤ))

theorem extend_bound (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (k : ℤ) :
    ‖extendCoeffs a k‖ ≤ C := by
  by_cases hk : 0 ≤ k
  · simp [extendCoeffs, hk, ha]
  · simpa [extendCoeffs, hk] using (norm_nonneg _).trans (ha 0)

theorem positive_shift_eq (a : ℕ → ℂ) (n k : ℕ) :
    extendCoeffs a ((n : ℤ)+(k : ℤ)) = a (n+k) := by
  have hn : 0 ≤ (n : ℤ)+(k : ℤ) := by omega
  simp only [extendCoeffs, ite_eq_left hn]
  congr 1

theorem negative_shift_eq (a : ℕ → ℂ) (n k : ℕ) :
    negativeCoeffs (fun i => extendCoeffs a ((n : ℤ)+i)) k =
      if 0 < k ∧ k ≤ n then a (n-k) else 0 := by
  by_cases hk : k = 0
  · simp [negativeCoeffs, hk]
  have hkp : 0 < k := Nat.pos_of_ne_zero hk
  by_cases hkn : k ≤ n
  · have hn : 0 ≤ (n : ℤ) + -(k : ℤ) := by omega
    have hkn' : 0 < k ∧ k ≤ n := ⟨hkp,hkn⟩
    simp [negativeCoeffs, hk, extendCoeffs, hn, hkn']
    congr 1
    omega
  · have hn : ¬ 0 ≤ (n : ℤ) + -(k : ℤ) := by omega
    simp [negativeCoeffs, hk, extendCoeffs, hn, hkn]

theorem P_powerSum (a : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    P a n z = powerSum (negativeCoeffs (fun i => extendCoeffs a ((n : ℤ)+i))) z⁻¹ := by
  rw [P_eq_backward a n z hz]
  unfold powerSum
  apply tsum_congr
  intro k
  rw [negative_shift_eq]
  split <;> simp

noncomputable def rightF (b : ℤ → ℂ) (z : ℂ) : ℂ :=
  powerSum (positiveCoeffs b) z

noncomputable def rightP (b : ℤ → ℂ) (z : ℂ) : ℂ :=
  powerSum (negativeCoeffs b) z⁻¹

theorem positive_bound (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    ∀ k, ‖positiveCoeffs b k‖ ≤ C := fun k => hb k

theorem negative_bound (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    ∀ k, ‖negativeCoeffs b k‖ ≤ C := by
  intro k
  by_cases hk : k = 0
  · simpa [negativeCoeffs,hk] using (norm_nonneg _).trans (hb 0)
  · simp [negativeCoeffs,hk,hb]

theorem rightF_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (rightF b) (ball 0 1) :=
  powerSum_holomorphic _ C (positive_bound b C hb)

theorem inversion_maps_exterior : MapsTo (fun z : ℂ => z⁻¹) {z : ℂ | 1 < ‖z‖} (ball 0 1) := by
  intro z hz
  rw [mem_ball, dist_zero_right, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

theorem rightP_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (rightP b) {z : ℂ | 1 < ‖z‖} := by
  apply (powerSum_holomorphic _ C (negative_bound b C hb)).comp
  · intro z hz
    exact (differentiableAt_inv (by intro h; change 1 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz)).differentiableWithinAt
  · exact inversion_maps_exterior

theorem actual_F_hol (a : ℕ → ℂ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (n : ℕ) :
    DifferentiableOn ℂ (F a n) (ball 0 1) :=
  powerSum_holomorphic (fun k => a (n+k)) C (fun _ => ha _)

theorem actual_P_hol (a : ℕ → ℂ) (n : ℕ) :
    DifferentiableOn ℂ (P a n) {z : ℂ | z ≠ 0} := by
  intro z hz
  unfold P
  have hn : z^n ≠ 0 := pow_ne_zero _ hz
  apply DifferentiableWithinAt.mul
  · exact ((differentiableAt_id.pow n).inv hn).differentiableWithinAt
  · apply DifferentiableWithinAt.fun_sum
    intro k hk
    fun_prop

theorem rightF_locallyUniform (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    TendstoLocallyUniformlyOn (fun j => F a (ns j)) (rightF b) atTop (ball 0 1) := by
  apply powerSum_locallyUniform _ _ C (fun j k => ha _) (positive_bound b C hb)
  intro k
  simpa only [positive_shift_eq, positiveCoeffs] using hlim (k : ℤ)

theorem rightP_locallyUniform (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    TendstoLocallyUniformlyOn (fun j => P a (ns j)) (rightP b) atTop {z : ℂ | 1 < ‖z‖} := by
  let c := fun j => negativeCoeffs (fun i => extendCoeffs a ((ns j : ℤ)+i))
  have hcb : ∀ j k, ‖c j k‖ ≤ C := fun j => negative_bound _ C (fun i => extend_bound a C ha _)
  have hc : ∀ k, Tendsto (fun j => c j k) atTop (𝓝 (negativeCoeffs b k)) := by
    intro k
    by_cases hk : k = 0
    · simp [c,negativeCoeffs,hk]
    · simpa [c,negativeCoeffs,hk] using hlim (-(k : ℤ))
  have ht := powerSum_locallyUniform c (negativeCoeffs b) C hcb (negative_bound b C hb) hc
  have hcont : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 < ‖z‖} :=
    continuousOn_id.inv₀ (fun z hz => by intro h; change z = 0 at h; change 1 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz)
  have hh := ht.comp _ inversion_maps_exterior hcont
  apply hh.congr
  · intro j z hz
    exact (P_powerSum a (ns j) z (by intro h; change 1 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz)).symm

end Ransford.Analytic

#print axioms Ransford.Analytic.extend_bound
#print axioms Ransford.Analytic.positive_shift_eq
#print axioms Ransford.Analytic.negative_shift_eq
#print axioms Ransford.Analytic.P_powerSum
#print axioms Ransford.Analytic.positive_bound
#print axioms Ransford.Analytic.negative_bound
#print axioms Ransford.Analytic.rightF_hol
#print axioms Ransford.Analytic.inversion_maps_exterior
#print axioms Ransford.Analytic.rightP_hol
#print axioms Ransford.Analytic.actual_F_hol
#print axioms Ransford.Analytic.actual_P_hol
#print axioms Ransford.Analytic.rightF_locallyUniform
#print axioms Ransford.Analytic.rightP_locallyUniform
