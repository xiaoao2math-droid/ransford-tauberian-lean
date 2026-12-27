import RevisedQuotientAux

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators ContDiff
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 500000

def rotatedCoeffs (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ := a n * z^n

theorem rotated_partialSum (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    S_N (rotatedCoeffs a z) n 1 = S_N a n z := by
  simp [S_N, Ransford.partialSum, rotatedCoeffs]

theorem rotated_F (a : ℕ → ℂ) (z w : ℂ) :
    F (rotatedCoeffs a z) 0 w = F a 0 (z*w) := by
  unfold F rotatedCoeffs
  apply tsum_congr
  intro n
  simp [mul_pow,mul_assoc]

theorem rotated_decay (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : Tendsto a atTop (𝓝 0)) : Tendsto (rotatedCoeffs a z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [rotatedCoeffs,norm_mul,norm_pow,hz] using ha.norm

theorem quotient_taylorInside (a : ℕ → ℂ) (c : ℂ) (C : ℝ) (ha : ∀ n, ‖a n‖ ≤ C) :
    TaylorInside (quotientCoeffs a c) := by
  intro r hr hr1
  let M := max C ‖quotientCoeffs a c 0‖
  have hg := summable_geometric_of_lt_one hr hr1
  have hn : Summable (fun n : ℕ => (n : ℝ)*r^n) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r) (by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1))
  have hsum : Summable (fun n : ℕ => M * (1+(n:ℝ))*r^n) := by
    have he (n : ℕ) : M * (1+(n:ℝ))*r^n = M * (r^n + (n:ℝ)*r^n) := by ring
    simp_rw [he]
    exact (hg.add hn).mul_left M
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) _ hsum
  intro n
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  have h := quotient_growth a c C ha (n : ℤ)
  simpa [M,extendCoeffs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using h

/-- Actual Taylor quotient identity after rotating the point to 1. -/
theorem quotient_F (a : ℕ → ℂ) (c : ℂ) (C : ℝ) (ha : ∀ n, ‖a n‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) :
    F (quotientCoeffs a c) 0 z = (F a 0 z-c)/(z-1) := by
  let q := quotientCoeffs a c
  have hqnorm := quotient_taylorInside a c C ha ‖z‖ (norm_nonneg _) hz
  have hqsum : Summable (fun n : ℕ => q n*z^n) := by
    apply hqnorm.of_norm_bounded
    intro n
    rw [norm_mul,norm_pow]
  have hasum : Summable (fun n : ℕ => a n*z^n) := by
    simpa [Nat.zero_add] using F_summable a C ha 0 z hz
  have hshift : Summable (fun n : ℕ => q n*z^(n+1)) := by
    have he (n : ℕ) : q n*z^(n+1) = (q n*z^n)*z := by rw [pow_succ,mul_assoc]
    simp_rw [he]
    exact hqsum.mul_right _
  have htail : Summable (fun n : ℕ => q (n+1)*z^(n+1)) :=
    hqsum.comp_injective Nat.succ_injective
  have hdiff (n : ℕ) : q n*z^(n+1)-q (n+1)*z^(n+1) = a (n+1)*z^(n+1) := by
    have he := quotientCoeffs_succ a c n
    change q (n+1)-q n = -a (n+1) at he
    rw [← sub_mul,show q n-q (n+1) = a (n+1) by linear_combination -he]
  have hq0 : q 0 = c-a 0 := by simp [q,quotientCoeffs,S_N,Ransford.partialSum]
  have hz1 : z-1 ≠ 0 := by
    intro h
    have hz' : z = 1 := sub_eq_zero.mp h
    rw [hz',norm_one] at hz
    exact (lt_irrefl _ hz)
  apply (eq_div_iff hz1).mpr
  change (∑' n : ℕ, q (0+n)*z^n)*(z-1) = (∑' n : ℕ, a (0+n)*z^n)-c
  simp only [Nat.zero_add]
  calc
    (∑' n : ℕ, q n*z^n)*(z-1) =
      (∑' n : ℕ, q n*z^(n+1)) - (q 0 + ∑' n : ℕ, q (n+1)*z^(n+1)) := by
      rw [show (∑' n : ℕ, q n*z^(n+1)) = (∑' n : ℕ, q n*z^n)*z by rw [← tsum_mul_right]; apply tsum_congr; intro n; rw [pow_succ]; ring,
        show (q 0 + ∑' n : ℕ, q (n+1)*z^(n+1)) = ∑' n : ℕ, q n*z^n by
          simpa using hqsum.tsum_eq_zero_add.symm]
      ring
    _ = (∑' n : ℕ, a (n+1)*z^(n+1))-q 0 := by
      rw [← show (∑' n : ℕ, q n*z^(n+1))-(∑' n : ℕ, q (n+1)*z^(n+1)) =
        ∑' n : ℕ, a (n+1)*z^(n+1) by rw [← hshift.tsum_sub htail]; simp_rw [hdiff]]
      ring
    _ = (∑' n : ℕ, a n*z^n)-c := by
      have hs : (∑' n : ℕ, a n*z^n) = a 0 + ∑' n : ℕ, a (n+1)*z^(n+1) := by
        simpa using hasum.tsum_eq_zero_add
      rw [hs,hq0]
      ring

/-- The quotient PF condition using the local angular coordinate centred
at the specified boundary point: F(ζ w)-c divided by w-1. A nonzero
constant factor ζ does not affect local pseudofunction behaviour. -/
def QuotientPFAt (a : ℕ → ℂ) (x : Ransford.Support.Angle) (c : ℂ) : Prop :=
  ∃ V : Set Ransford.Support.Angle, IsOpen V ∧ (0 : Ransford.Support.Angle) ∈ V ∧
    LocalPFBoundary (quotientCoeffs (rotatedCoeffs a (ζ x)) c) V

theorem corollary_1_2_revised (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) (x : Ransford.Support.Angle) (c : ℂ)
    (hq : QuotientPFAt a x c) : Tendsto (fun N => S_N a N (ζ x)) atTop (𝓝 c) := by
  have hdec := theorem_1_1_revised_inclusive a E hE ha hbounded hpf
  obtain ⟨V,hV,h0,hqpf⟩ := hq
  have ht := cited_tauberian_pf_at_one (rotatedCoeffs a (ζ x)) c
    (rotated_decay a _ (char_norm x) hdec) V hV h0 hqpf
  simpa only [rotated_partialSum] using ht

theorem regular_set_open (a : ℕ → ℂ) : IsOpen {x | RegularAt a x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hx
  have hopen : IsOpen (ζ ⁻¹' W) := hW.preimage unitChar.cont
  apply mem_of_superset (hopen.mem_nhds hxW)
  intro y hy
  exact ⟨W,H,hW,hy,hH,hagree⟩

/-- The Fatou--Riesz regular-arc part, using the already verified proof
of the classical theorem invoked in the revised Corollary 1.2. -/
theorem corollary_1_2_regular_revised (a : ℕ → ℂ) (E : Set Ransford.Support.Angle)
    (hE : IsClosed E) (ha : TaylorInside a)
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ N, ‖S_N a N (ζ x)‖ ≤ M)
    (hpf : LocalPFBoundary a Eᶜ) (I : Set Ransford.Support.Angle) (hI : IsCompact I)
    (hIR : ∀ x ∈ I, RegularAt a x) :
    TendstoUniformlyOn (fun N x => S_N a N (ζ x)) (circleBoundary a) atTop I := by
  let E' : Set Ransford.Support.Angle := {x | RegularAt a x}ᶜ
  have hE' : IsClosed E' := (regular_set_open a).isClosed_compl
  have hreg : ∀ x ∉ E', RegularAt a x := by
    intro x hx
    simpa [E'] using hx
  have hsub : I ⊆ E'ᶜ := by
    intro x hx
    simpa [E'] using hIR x hx
  exact fatou_riesz_fourier_cutoff a (theorem_1_1_revised_inclusive a E hE ha hbounded hpf)
    E' hE' hreg I hI hsub

end Ransford.Manuscript
#print axioms Ransford.Manuscript.quotient_F
#print axioms Ransford.Manuscript.corollary_1_2_revised
#print axioms Ransford.Manuscript.corollary_1_2_regular_revised
