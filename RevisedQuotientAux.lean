import RevisedTauberAux

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 400000

theorem int_step_bound (q : ℤ → ℂ) (M : ℝ)
    (h : ∀ i : ℤ, ‖q (i+1)-q i‖ ≤ M) (i j : ℤ) :
    ‖q i-q j‖ ≤ M * |((i-j : ℤ) : ℝ)| := by
  have hn (x : ℤ) (n : ℕ) : ‖q (x+(n : ℤ))-q x‖ ≤ M*(n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : q (x+((n+1 : ℕ) : ℤ))-q x =
          (q (x+(n:ℤ)+1)-q (x+(n:ℤ))) + (q (x+(n:ℤ))-q x) := by
        push_cast
        rw [show x+((n:ℤ)+1) = x+(n:ℤ)+1 by ring]
        ring
      rw [he]
      exact (norm_add_le _ _).trans (by
        push_cast
        linarith [h (x+(n:ℤ)),ih])
  by_cases hij : j ≤ i
  · let n := (i-j).toNat
    have he : (n : ℤ) = i-j := Int.toNat_of_nonneg (sub_nonneg.mpr hij)
    have hcast : (n : ℝ) = ((i-j : ℤ) : ℝ) := by exact_mod_cast he
    have hEq : j + (n : ℤ) = i := by omega
    rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hij : (0:ℝ) ≤ ((i-j:ℤ):ℝ))]
    simpa [hEq,hcast] using hn j n
  · have hij' : i ≤ j := le_of_not_ge hij
    let n := (j-i).toNat
    have he : (n : ℤ) = j-i := Int.toNat_of_nonneg (sub_nonneg.mpr hij')
    have hcast : (n : ℝ) = -((i-j : ℤ) : ℝ) := by
      rw [← Int.cast_neg]; exact_mod_cast (show (n : ℤ) = -(i-j) by omega)
    have hEq : i + (n : ℤ) = j := by omega
    rw [← norm_neg,neg_sub,abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr hij' : ((i-j:ℤ):ℝ) ≤ 0)]
    simpa [hEq,hcast] using hn i n

/-- Moving a fixed integer number of steps preserves convergence to zero
of adjacent differences. -/
theorem shifted_step_decay (q : ℤ → ℂ)
    (h : Tendsto (fun n : ℕ => q ((n : ℤ)+1)-q (n : ℤ)) atTop (𝓝 0))
    (k : ℤ) : Tendsto (fun n : ℕ => q ((n:ℤ)+k+1)-q ((n:ℤ)+k)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => ((n:ℤ)+k).toNat) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (N+k.natAbs)] with n hn
    omega
  apply (h.comp hshift).congr'
  filter_upwards [eventually_ge_atTop k.natAbs] with n hn
  have he : (0:ℤ) ≤ (n:ℤ)+k := by omega
  simp [Int.toNat_of_nonneg he]

theorem int_fixed_difference_decay (q : ℤ → ℂ)
    (h : Tendsto (fun n : ℕ => q ((n:ℤ)+1)-q (n:ℤ)) atTop (𝓝 0))
    (k : ℤ) : Tendsto (fun n : ℕ => q ((n:ℤ)-k)-q (n:ℤ)) atTop (𝓝 0) := by
  have hp (m : ℕ) : Tendsto (fun n : ℕ => q ((n:ℤ)+(m:ℤ))-q (n:ℤ)) atTop (𝓝 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht := (shifted_step_decay q h m).add ih
      simp only [add_zero] at ht
      apply ht.congr'
      filter_upwards [] with n
      simp only [Nat.cast_succ]
      rw [show (n:ℤ)+((m:ℤ)+1) = (n:ℤ)+(m:ℤ)+1 by ring]
      ring
  have hn (m : ℕ) : Tendsto (fun n : ℕ => q ((n:ℤ)-(m:ℤ))-q (n:ℤ)) atTop (𝓝 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht := (shifted_step_decay q h (-((m:ℤ)+1))).neg.add ih
      simp only [neg_zero,zero_add] at ht
      apply ht.congr'
      filter_upwards [] with n
      simp only [Nat.cast_succ]
      rw [show (n:ℤ)+(-((m:ℤ)+1))+1 = (n:ℤ)-(m:ℤ) by ring,
        show (n:ℤ)+(-((m:ℤ)+1)) = (n:ℤ)-((m:ℤ)+1) by ring]
      ring
  cases k with
  | ofNat m => exact hn m
  | negSucc m =>
    apply (hp (m+1)).congr'
    filter_upwards [] with n
    rw [show (n:ℤ)-Int.negSucc m = (n:ℤ)+((m+1:ℕ):ℤ) by omega]

-- Taylor coefficients of the quotient at a rotated point 1.
def quotientCoeffs (a : ℕ → ℂ) (c : ℂ) (n : ℕ) : ℂ := c - S_N a n 1

theorem quotientCoeffs_succ (a : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    quotientCoeffs a c (n+1)-quotientCoeffs a c n = -a (n+1) := by
  unfold quotientCoeffs S_N Ransford.partialSum
  rw [Finset.sum_range_succ]
  simp

theorem quotient_ext_succ (a : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    extendCoeffs (quotientCoeffs a c) ((n : ℤ)+1) -
      extendCoeffs (quotientCoeffs a c) (n : ℤ) = -a (n+1) := by
  rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega]
  have hn0 : (0:ℤ) ≤ (n:ℤ)+1 := by omega
  simpa [extendCoeffs, hn0] using quotientCoeffs_succ a c n

theorem quotient_step_bound (a : ℕ → ℂ) (c : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C) :
    ∀ k : ℤ, ‖extendCoeffs (quotientCoeffs a c) (k+1) -
      extendCoeffs (quotientCoeffs a c) k‖ ≤ max C ‖quotientCoeffs a c 0‖ := by
  intro k
  by_cases hk : 0 ≤ k
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hk
    subst k
    rw [quotient_ext_succ,norm_neg]
    exact (ha _).trans (le_max_left _ _)
  · by_cases hk1 : k = -1
    · subst k
      simp [extendCoeffs]
    · have hneg : ¬ 0 ≤ k+1 := by omega
      unfold extendCoeffs
      rw [ite_eq_right hk,ite_eq_right hneg,sub_self,norm_zero]
      exact (norm_nonneg _).trans (le_max_right _ _)

theorem quotient_growth (a : ℕ → ℂ) (c : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C) (k : ℤ) :
    ‖extendCoeffs (quotientCoeffs a c) k‖ ≤
      max C ‖quotientCoeffs a c 0‖ * (1+|(k : ℝ)|) := by
  let q := extendCoeffs (quotientCoeffs a c)
  let M := max C ‖quotientCoeffs a c 0‖
  have hd := int_step_bound q M (quotient_step_bound a c C ha) k 0
  have h0 : q 0 = quotientCoeffs a c 0 := by simp [q,extendCoeffs]
  have hb0 : ‖q 0‖ ≤ M := h0 ▸ le_max_right C _
  change ‖q k‖ ≤ M * (1+|(k : ℝ)|)
  calc
    ‖q k‖ = ‖(q k-q 0)+q 0‖ := by ring_nf
    _ ≤ ‖q k-q 0‖ + ‖q 0‖ := norm_add_le _ _
    _ ≤ M * |((k-0:ℤ):ℝ)| + M := add_le_add hd hb0
    _ = _ := by simp; ring

theorem quotient_offset_bound (a : ℕ → ℂ) (c : ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C) (n : ℕ) (k : ℤ) :
    ‖extendCoeffs (quotientCoeffs a c) ((n:ℤ)-k) -
      extendCoeffs (quotientCoeffs a c) (n:ℤ)‖ ≤
      max C ‖quotientCoeffs a c 0‖ * |(k : ℝ)| := by
  have hh := int_step_bound _ _ (quotient_step_bound a c C ha) ((n:ℤ)-k) (n:ℤ)
  rw [show ((n:ℤ)-k)-(n:ℤ) = -k by ring, Int.cast_neg,abs_neg] at hh
  exact hh

theorem quotient_offset_decay (a : ℕ → ℂ) (c : ℂ) (ha : Tendsto a atTop (𝓝 0)) (k : ℤ) :
    Tendsto (fun n : ℕ => extendCoeffs (quotientCoeffs a c) ((n:ℤ)-k) -
      extendCoeffs (quotientCoeffs a c) (n:ℤ)) atTop (𝓝 0) := by
  apply int_fixed_difference_decay
  simp_rw [quotient_ext_succ]
  simpa using (ha.comp (tendsto_add_atTop_nat 1)).neg

/-- The needed vanishing-coefficient case of Debruyne--Vindas Theorem 6.2(ii),
at boundary point 1, as proved through the localized quotient coefficients. -/
theorem cited_tauberian_pf_at_one (a : ℕ → ℂ) (c : ℂ)
    (ha : Tendsto a atTop (𝓝 0)) (V : Set Ransford.Support.Angle)
    (hV : IsOpen V) (h0 : (0 : Ransford.Support.Angle) ∈ V)
    (hpf : LocalPFBoundary (quotientCoeffs a c) V) :
    Tendsto (fun n => S_N a n 1) atTop (𝓝 c) := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto_cofinite (extended_coeff_decay a ha)).exists_norm_le
  have haC (n : ℕ) : ‖a n‖ ≤ C := by simpa [extendCoeffs] using hC (extendCoeffs a (n:ℤ)) ⟨(n:ℤ),rfl⟩
  have hz := local_pf_tauberian_increment (quotientCoeffs a c) _ _ (quotient_growth a c C haC)
    (quotient_offset_bound a c C haC) (quotient_offset_decay a c ha)
    V hV h0 hpf
  have ht := tendsto_const_nhds (x := c) |>.sub hz
  have he (n : ℕ) : c - quotientCoeffs a c n = S_N a n 1 := by unfold quotientCoeffs; ring
  simpa [he] using ht

/-- Bounded-coefficient case of the cited pseudomeasure quotient criterion at 1. -/
theorem cited_tauberian_pm_at_one (a : ℕ → ℂ) (c C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C) (V : Set Ransford.Support.Angle)
    (hV : IsOpen V) (h0 : (0 : Ransford.Support.Angle) ∈ V)
    (hpm : LocalPMBoundary (quotientCoeffs a (c:ℂ)) V) :
    ∃ M : ℝ, ∀ n, ‖S_N a n 1‖ ≤ M := by
  obtain ⟨D,hD⟩ := local_pm_tauberian_increment (quotientCoeffs a (c:ℂ)) _ _
    (quotient_growth a (c:ℂ) C ha) (quotient_offset_bound a (c:ℂ) C ha) V hV h0 hpm
  refine ⟨‖(c:ℂ)‖+D,fun n => ?_⟩
  have he : S_N a n 1 = (c:ℂ) - quotientCoeffs a (c:ℂ) n := by unfold quotientCoeffs; ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hD n))

end Ransford.Manuscript
#print axioms Ransford.Manuscript.int_step_bound
#print axioms Ransford.Manuscript.int_fixed_difference_decay
#print axioms Ransford.Manuscript.quotientCoeffs_succ
#print axioms Ransford.Manuscript.cited_tauberian_pf_at_one
#print axioms Ransford.Manuscript.cited_tauberian_pm_at_one
