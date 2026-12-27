import RansfordExampleBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral

open Set Filter Complex Metric
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
namespace Ransford.Example

def series (a : ℕ → ℂ) (z : ℂ) := ∑' n : ℕ, a n*z^n
def eulerCoeff (a : ℕ → ℂ) (n : ℕ) := a n*(n : ℂ)
def euler (f : ℂ → ℂ) (z : ℂ) := z*deriv f z

/-- Euler differentiation of a bounded-coefficient Taylor series. -/
theorem euler_series (a : ℕ → ℂ) (C : ℝ) (hC : ∀ n, ‖a n‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (series a) (∑' n : ℕ, a n*(n : ℂ)*z^(n-1)) z ∧
      euler (series a) z = series (eulerCoeff a) z := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let r := (‖z‖+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hz' : z ∈ ball (0 : ℂ) r := by rw [mem_ball,dist_zero_right]; dsimp [r]; linarith
  have hs : Summable (fun n : ℕ => C/r * (n : ℝ) * r^n) := by
    simpa only [pow_one, mul_assoc] using (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])).mul_left (C/r)
  have hp (n : ℕ) (w : ℂ) (hw : w ∈ ball 0 r) :
      ‖a n*(n : ℂ)*w^(n-1)‖ ≤ C/r*(n : ℝ)*r^n := by
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
    by_cases hn : n=0
    · simp [hn]
    · have hw' : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
      calc
        _ ≤ C*(n : ℝ)*r^(n-1) := by gcongr; exact hC n
        _ = _ := by
          rw [show n = (n-1)+1 by omega] at *
          simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
          field_simp
  have hd : HasDerivAt (series a) (∑' n : ℕ, a n*(n : ℂ)*z^(n-1)) z := by
    apply hasDerivAt_tsum_of_isPreconnected hs isOpen_ball (convex_ball _ _).isPreconnected
      (fun n w hw => by
        simpa [mul_assoc] using (hasDerivAt_pow n w).const_mul (a n)) hp (mem_ball_self hr)
    · apply (summable_geometric_of_lt_one (by norm_num : 0 ≤ (0 : ℝ)) (by norm_num)).mul_left C |>.of_norm_bounded
      intro n
      rw [norm_mul,norm_pow,norm_zero]
      exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
    · exact hz'
  refine ⟨hd,?_⟩
  change z * deriv (series a) z = ∑' n : ℕ, a n*(n : ℂ)*z^n
  rw [hd.deriv,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  · rw [show z^n = z^(n-1)*z by rw [← pow_succ]; congr; omega]
    ring

theorem gCoeff_le_one (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (k : ℕ) : ‖gCoeff eta k‖ ≤ 1 := by
  apply (gCoeff_bound eta heta k).trans
  by_cases h : k=0
  · simp [h]
  · have hk : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact (div_le_one (by positivity)).mpr (by nlinarith)
theorem euler_gCoeff_le_one (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (k : ℕ) :
    ‖eulerCoeff (gCoeff eta) k‖ ≤ 1 := by
  rw [eulerCoeff,norm_mul,Complex.norm_natCast]
  by_cases h : k=0
  · simp [h]
  · have hk : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    apply (mul_le_mul_of_nonneg_right (gCoeff_bound eta heta k) (by positivity)).trans
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by positivity)).mpr (by nlinarith)

theorem g_euler_twice (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    euler (euler (series (gCoeff eta))) z = series (eulerCoeff (eulerCoeff (gCoeff eta))) z := by
  have hEq : euler (series (gCoeff eta)) =ᶠ[𝓝 z] series (eulerCoeff (gCoeff eta)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact (euler_series _ 1 (gCoeff_le_one eta heta) w (mem_ball_zero_iff.mp hw)).2
  change z*deriv (euler (series (gCoeff eta))) z = _
  rw [hEq.deriv_eq]
  exact (euler_series _ 1 (euler_gCoeff_le_one eta heta) z hz).2

def rationalD2 (eta : ℕ → ℂ) (z : ℂ) :=
  ∑' j : ℕ, (theta j : ℂ)*(star (eta j)*z)/(1-star (eta j)*z)

theorem g_euler2_rational (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    series (eulerCoeff (eulerCoeff (gCoeff eta))) z = rationalD2 eta z := by
  have hterm (k : ℕ) : eulerCoeff (eulerCoeff (gCoeff eta)) (k+1) * z^(k+1) =
      ∑' j : ℕ, (theta j : ℂ)*(star (eta j)*z)^(k+1) := by
    unfold eulerCoeff gCoeff
    simp_rw [← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [mul_pow]
    push_cast
    field_simp
  have hnorm (p : ℕ × ℕ) : ‖(theta p.2 : ℂ)*(star (eta p.2)*z)^(p.1+1)‖ =
      theta p.2 * ‖z‖^(p.1+1) := by
    rw [norm_mul,norm_pow,norm_mul,norm_star,heta,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (theta_pos p.2)]
  have hmajor : Summable (fun p : ℕ × ℕ => theta p.2 * ‖z‖^(p.1+1)) := by
    apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => theta p.2 * ‖z‖^(p.1+1)) (fun p => mul_nonneg (theta_pos p.2).le (pow_nonneg (norm_nonneg z) _))).mpr
    refine ⟨fun k => theta_summable.mul_right (‖z‖^(k+1)),?_⟩
    simp_rw [tsum_mul_right,theta_tsum,one_mul,pow_succ]
    exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right _
  have hsum : Summable (fun p : ℕ × ℕ => (theta p.2 : ℂ)*(star (eta p.2)*z)^(p.1+1)) :=
    hmajor.of_norm_bounded (fun p => (hnorm p).le)
  have hs0 : Summable (fun k => eulerCoeff (eulerCoeff (gCoeff eta)) k*z^k) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded
    intro k
    rw [norm_mul,norm_pow]
    by_cases hk : k=0
    · simp [hk,eulerCoeff]
    · rw [eulerCoeff,eulerCoeff,norm_mul,norm_mul,Complex.norm_natCast]
      have hb := gCoeff_bound eta heta k
      have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h : ‖gCoeff eta k‖*(k : ℝ)*(k : ℝ) ≤ 1 := by
        calc _ ≤ (1/(k : ℝ)^2)*(k : ℝ)*(k : ℝ) := by gcongr
             _ = 1 := by field_simp
      exact mul_le_of_le_one_left (by positivity) h
  unfold series rationalD2
  rw [hs0.tsum_eq_zero_add]
  rw [show eulerCoeff (eulerCoeff (gCoeff eta)) 0*z^0 = 0 by simp [eulerCoeff],zero_add]
  simp_rw [hterm]
  have hc : (∑' j : ℕ, ∑' k : ℕ, (theta j : ℂ)*(star (eta j)*z)^(k+1)) = (∑' k : ℕ, ∑' j : ℕ, (theta j : ℂ)*(star (eta j)*z)^(k+1)) := Summable.tsum_comm (f := fun k j : ℕ => (theta j : ℂ)*(star (eta j)*z)^(k+1)) hsum
  rw [← hc]
  apply tsum_congr
  intro j
  rw [tsum_mul_left]
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one (by rw [norm_mul,norm_star,heta,one_mul]; exact hz)]
  field_simp [show 1-star (eta j)*z ≠ 0 by
    intro h
    have hn : ‖star (eta j)*z‖ < 1 := by rw [norm_mul,norm_star,heta,one_mul]; exact hz
    rw [← sub_eq_zero.mp h,norm_one] at hn
    linarith]

theorem euler2_identity (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    euler (euler (series (gCoeff eta))) z = rationalD2 eta z :=
  (g_euler_twice eta heta z hz).trans (g_euler2_rational eta heta z hz)

/-- Real-part lower bound used for every off-pole summand in D²g. -/
theorem re_fraction_lower (q : ℂ) (hq : ‖q‖ < 1) : -(1/2 : ℝ) ≤ (q/(1-q)).re := by
  have hn : 1-q ≠ 0 := by intro h; rw [← sub_eq_zero.mp h,norm_one] at hq; linarith
  have hs := Complex.sq_norm q
  rw [Complex.normSq_apply] at hs
  have hre : (q/(1-q)).re = (q.re*(1-q.re)-q.im^2)/Complex.normSq (1-q) := by
    rw [Complex.div_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [hre,le_div_iff₀ (Complex.normSq_pos.mpr hn),Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  nlinarith [sq_nonneg ‖q‖,mul_self_lt_mul_self (norm_nonneg q) hq]

theorem rationalD2_summable (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun j => (theta j : ℂ)*(star (eta j)*z)/(1-star (eta j)*z)) := by
  apply (theta_summable.mul_right (‖z‖/(1-‖z‖))).of_norm_bounded
  intro j
  rw [norm_div,norm_mul,norm_mul,norm_star,heta,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (theta_pos j),mul_div_assoc]
  have h : 1-‖z‖ ≤ ‖1-star (eta j)*z‖ := by
    have h' := norm_sub_norm_le (1 : ℂ) (star (eta j)*z)
    rwa [norm_one,norm_mul,norm_star,heta,one_mul] at h'
  gcongr; exact (theta_pos j).le

theorem rationalD2_spike (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (j : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    theta j * r/(1-r) - 1/2 ≤ (rationalD2 eta ((r : ℂ)*eta j)).re := by
  let z := (r : ℂ)*eta j
  have hz : ‖z‖ < 1 := by dsimp [z]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,heta,mul_one]; exact hr1
  let f := fun i : ℕ => ((theta i : ℂ)*(star (eta i)*z)/(1-star (eta i)*z)).re
  have hs : Summable f := (Complex.hasSum_re (rationalD2_summable eta heta z hz).hasSum).summable
  have hsum : Summable (fun i => f i + theta i/2) := hs.add (theta_summable.div_const 2)
  have hnon (i : ℕ) : 0 ≤ f i + theta i/2 := by
    have hq : ‖star (eta i)*z‖ < 1 := by rw [norm_mul,norm_star,heta,one_mul]; exact hz
    have h := mul_le_mul_of_nonneg_left (re_fraction_lower _ hq) (theta_pos i).le
    dsimp [f]
    rw [mul_div_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change theta i * -(1/2 : ℝ) ≤ theta i * ((starRingEnd ℂ (eta i))*z/(1-(starRingEnd ℂ (eta i))*z)).re at h
    linarith
  have hj := hsum.le_tsum j (fun i _ => hnon i)
  have he : star (eta j)*z = (r : ℂ) := by
    dsimp [z]
    rw [mul_comm (r : ℂ),← mul_assoc,Complex.conj_mul']
    simp [heta]
  have hfj : f j = theta j*r/(1-r) := by
    unfold f
    rw [he,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
  rw [hfj,hs.tsum_add (theta_summable.div_const 2),tsum_div_const,theta_tsum] at hj
  have hrw : ∑' i : ℕ, f i = (rationalD2 eta z).re := by
    unfold rationalD2; exact (Complex.re_tsum (rationalD2_summable eta heta z hz)).symm
  rw [hrw] at hj
  linarith [theta_pos j]

end Ransford.Example

#print axioms Ransford.Example.euler_series
#print axioms Ransford.Example.g_euler_twice
#print axioms Ransford.Example.re_fraction_lower
#print axioms Ransford.Example.rationalD2_spike

#print axioms Ransford.Example.euler2_identity
