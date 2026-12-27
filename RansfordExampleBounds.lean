import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

open Set Filter Complex Metric
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000

namespace Ransford.Example

def weight (j : ℕ) : ℝ := (1/4)^(j+1)
def theta (j : ℕ) : ℝ := (1/2)^(j+1)
def radius (j : ℕ) : ℝ := 1-(1/8)^(j+1)
def center (j : ℕ) : ℂ := Complex.exp (Complex.I*(theta j : ℂ))
def pole (j : ℕ) : ℂ := (radius j : ℂ)*Complex.exp (-Complex.I*(theta j : ℂ))
def pCoeff (k : ℕ) : ℂ := ∑' j : ℕ, (weight j : ℂ)*pole j^k
def pValue (z : ℂ) : ℂ := ∑' j : ℕ, (weight j : ℂ)/(1-pole j*z)
def partialSum (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range n, a k*z^k

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity
theorem theta_pos (j : ℕ) : 0 < theta j := by unfold theta; positivity
theorem theta_le_half (j : ℕ) : theta j ≤ 1/2 := by
  unfold theta
  rw [pow_succ]
  have h : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
theorem radius_bounds (j : ℕ) : 1/2 ≤ radius j ∧ radius j < 1 := by
  unfold radius
  have h : (1/8 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h' : 0 < (1/8 : ℝ)^(j+1) := by positivity
  rw [pow_succ] at h' ⊢
  constructor <;> linarith

theorem center_norm (j : ℕ) : ‖center j‖ = 1 := by
  unfold center
  rw [Complex.norm_exp]
  simp [Complex.mul_re]
theorem pole_norm (j : ℕ) : ‖pole j‖ = radius j := by
  unfold pole
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [(radius_bounds j).1])]
  simp [Complex.mul_re,Complex.neg_re]
theorem pole_center (j : ℕ) : pole j * center j = (radius j : ℂ) := by
  unfold pole center
  rw [mul_assoc, ← Complex.exp_add]
  rw [show -Complex.I*(theta j : ℂ) + Complex.I*(theta j : ℂ) = 0 by ring, Complex.exp_zero,mul_one]

theorem weight_summable : Summable weight := by
  unfold weight
  simpa only [pow_succ] using (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)).mul_right (1/4)
theorem theta_summable : Summable theta := by
  unfold theta
  simpa only [pow_succ] using (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_right (1/2)
theorem weight_theta (j : ℕ) : weight j = theta j * theta j := by
  unfold weight theta
  rw [← mul_pow]
  norm_num
theorem pole_tendsto : Tendsto pole atTop (𝓝 1) := by
  have ht : Tendsto theta atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun j : ℕ => (1/8 : ℝ)^(j+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto radius atTop (𝓝 1) := by
    unfold radius
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hc : Tendsto (fun j => (theta j : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hd : Tendsto (fun j => (radius j : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_one,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have he : Tendsto (fun j => Complex.exp (-Complex.I*(theta j : ℂ))) atTop (𝓝 1) := by
    have hh : Tendsto (fun j => -Complex.I*(theta j : ℂ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hc.const_mul (-Complex.I)
    simpa only [Complex.exp_zero,Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp hh
  unfold pole
  simpa only [one_mul] using hd.mul he

theorem pole_mul_lt_one (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖pole j*z‖ < 1 := by
  rw [norm_mul,pole_norm]
  exact (mul_le_of_le_one_right (by linarith [(radius_bounds j).1]) hz).trans_lt (radius_bounds j).2

theorem denom_pos (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 < ‖1-pole j*z‖ := by
  apply norm_pos_iff.mpr
  intro h
  have := pole_mul_lt_one j z hz
  rw [← sub_eq_zero.mp h,norm_one] at this
  exact (lt_irrefl _ this)

theorem denom_at_one (j : ℕ) : theta j/4 ≤ ‖1-pole j‖ := by
  have hp : 0 < theta j := theta_pos j
  have hθ : theta j ≤ 1/2 := theta_le_half j
  have hc : theta j^3 ≤ theta j := by
    calc
      theta j^3 = theta j*theta j*theta j := by ring
      _ ≤ theta j*1*1 := by gcongr <;> linarith
      _ = theta j := by ring
  have hs := (le_abs_self (theta j-Real.sin (theta j))).trans (Real.abs_sub_sin_le _)
  rw [abs_of_pos hp] at hs
  have hs1 : theta j/2 ≤ Real.sin (theta j) := by linarith
  have hs0 : 0 ≤ Real.sin (theta j) := (by positivity : 0 ≤ theta j/2).trans hs1
  have hI : (1-pole j).im = radius j * Real.sin (theta j) := by
    unfold pole
    simp [Complex.sub_im,Complex.mul_im,Complex.exp_im,Real.sin_neg,Complex.mul_re,Complex.neg_re,Complex.neg_im]
  have hnorm := Complex.abs_im_le_norm (1-pole j)
  rw [hI,abs_of_nonneg (mul_nonneg (by linarith [(radius_bounds j).1]) hs0)] at hnorm
  calc
    theta j/4 = (1/2)*(theta j/2) := by ring
    _ ≤ radius j * Real.sin (theta j) := mul_le_mul (radius_bounds j).1 hs1 (by positivity) (by linarith [(radius_bounds j).1])
    _ ≤ _ := hnorm

theorem boundary_majorant_summable (z : ℂ) (hz : ‖z‖ = 1) :
    Summable (fun j : ℕ => 2*weight j / ‖1-pole j*z‖) := by
  by_cases he : z = 1
  · subst z
    have hs := theta_summable.mul_left 8
    refine hs.of_norm_bounded ?_
    intro j
    have hw := weight_pos j
    have ht := theta_pos j
    rw [mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*weight j/‖1-pole j‖)]
    apply (div_le_iff₀ (by simpa using denom_pos j 1 (by simp))).mpr
    have h := mul_le_mul_of_nonneg_left (denom_at_one j) (by positivity : 0 ≤ 8*theta j)
    rw [weight_theta]
    calc
      2*(theta j*theta j) = (8*theta j)*(theta j/4) := by ring
      _ ≤ _ := h
  · have hp : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have hlim : Tendsto (fun j => ‖1-pole j*z‖) atTop (𝓝 ‖1-z‖) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ)) |>.sub (pole_tendsto.mul_const z)).norm
    have hev : ∀ᶠ j in atTop, ‖1-z‖/2 < ‖1-pole j*z‖ :=
      hlim.eventually (lt_mem_nhds (half_lt_self hp))
    apply ((weight_summable.mul_left (4/‖1-z‖))).of_norm_bounded_eventually_nat
    filter_upwards [hev] with j hj
    have hw := weight_pos j
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*weight j/‖1-pole j*z‖)]
    apply (div_le_iff₀ (denom_pos j z hz.le)).mpr
    rw [show 2*weight j = (4/‖1-z‖*weight j)*(‖1-z‖/2) by field_simp [hp.ne']; ring]
    exact mul_le_mul_of_nonneg_left hj.le (by positivity)

theorem geometric_piece_bound (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, q^k‖ ≤ 2/‖1-q‖ := by
  have hd : 0 < ‖1-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro he; rw [← he,norm_one] at hq; linarith))
  have he : (1-q)*(∑ k ∈ Finset.range n, q^k) = 1-q^n := by
    rw [mul_comm,show 1-q = -(q-1) by ring,mul_neg,geom_sum_mul]
    ring
  rw [le_div_iff₀ hd,mul_comm,← norm_mul,he]
  exact (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := n)])

theorem pCoeff_summable (k : ℕ) : Summable (fun j => (weight j : ℂ)*pole j^k) := by
  apply weight_summable.of_norm_bounded
  intro j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j),norm_pow,pole_norm]
  exact mul_le_of_le_one_right (weight_pos j).le (pow_le_one₀ (by linarith [(radius_bounds j).1]) (radius_bounds j).2.le)

theorem pValue_summable (z : ℂ) (hz : ‖z‖ = 1) :
    Summable (fun j => (weight j : ℂ)/(1-pole j*z)) := by
  apply (boundary_majorant_summable z hz).of_norm_bounded
  intro j
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j)]
  gcongr
  linarith [weight_pos j]

theorem p_partial_exchange (z : ℂ) (n : ℕ) :
    partialSum pCoeff n z = ∑' j : ℕ, (weight j : ℂ)*∑ k ∈ Finset.range n, (pole j*z)^k := by
  unfold partialSum pCoeff
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun k _ => (pCoeff_summable k).mul_right (z^k))]
  apply tsum_congr
  intro j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_pow]
  ring

theorem p_boundary_converges (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun n => partialSum pCoeff n z) atTop (𝓝 (pValue z)) := by
  have hlim (j : ℕ) : Tendsto (fun n : ℕ => (weight j : ℂ)*∑ k ∈ Finset.range n, (pole j*z)^k)
      atTop (𝓝 ((weight j : ℂ)/(1-pole j*z))) := by
    simpa only [div_eq_mul_inv] using ((hasSum_geometric_of_norm_lt_one (pole_mul_lt_one j z hz.le)).tendsto_sum_nat).const_mul (weight j : ℂ)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n j : ℕ => (weight j : ℂ)*∑ k ∈ Finset.range n, (pole j*z)^k)
    (g := fun j => (weight j : ℂ)/(1-pole j*z)) (bound := fun j => 2*weight j/‖1-pole j*z‖)
    (boundary_majorant_summable z hz) hlim (Eventually.of_forall (fun n j => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j)]
      exact (mul_le_mul_of_nonneg_left (geometric_piece_bound _ (pole_mul_lt_one j z hz.le) n) (weight_pos j).le).trans (by rw [← mul_div_assoc,mul_comm (weight j) 2])))
  exact h.congr (fun n => (p_partial_exchange z n).symm)

theorem real_part_inverse_positive (q : ℂ) (hq : ‖q‖ < 1) : 0 ≤ ((1-q)⁻¹).re := by
  rw [Complex.inv_re,Complex.sub_re,Complex.one_re]
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm q).trans hq.le)) (Complex.normSq_nonneg _)

theorem p_boundary_spikes (j : ℕ) : (2 : ℝ)^(j+1) ≤ (pValue (center j)).re := by
  have hz := center_norm j
  have hs := pValue_summable (center j) hz
  have hn (i : ℕ) : 0 ≤ ((weight i : ℂ)/(1-pole i*center j)).re := by
    rw [div_eq_mul_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (weight_pos i).le (real_part_inverse_positive _ (pole_mul_lt_one i _ hz.le))
  have hl := (Complex.hasSum_re hs.hasSum).summable.le_tsum j (fun i _ => hn i)
  rw [← Complex.re_tsum hs] at hl
  change _ ≤ (pValue (center j)).re
  refine le_trans ?_ hl
  rw [pole_center]
  have he : ((weight j : ℂ)/(1-(radius j : ℂ))).re = weight j/(1-radius j) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
  rw [he]
  unfold weight radius
  rw [sub_sub_cancel]
  rw [← div_pow]
  norm_num

/-- The second summand in the manuscript, with eta a unit-circle sequence.
The division by k^2 is zero at k=0, as in the original series starting at k=1. -/
def gCoeff (eta : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑' j : ℕ, (theta j : ℂ)*(star (eta j))^k/(k : ℂ)^2

theorem g_pieces_norm (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (j k : ℕ) :
    ‖(theta j : ℂ)*(star (eta j))^k/(k : ℂ)^2‖ = theta j/(k : ℝ)^2 := by
  rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (theta_pos j),
    norm_star,heta,one_pow,mul_one,Complex.norm_natCast]

theorem gCoeff_inner_summable (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (k : ℕ) :
    Summable (fun j => (theta j : ℂ)*(star (eta j))^k/(k : ℂ)^2) :=
  (theta_summable.div_const ((k : ℝ)^2)).of_norm_bounded (fun j => (g_pieces_norm eta heta j k).le)

theorem theta_tsum : ∑' j : ℕ, theta j = 1 := by
  unfold theta
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
  norm_num

theorem gCoeff_bound (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (k : ℕ) :
    ‖gCoeff eta k‖ ≤ 1/(k : ℝ)^2 := by
  have hnorm : Summable (fun j => ‖(theta j : ℂ)*(star (eta j))^k/(k : ℂ)^2‖) := by
    simpa only [g_pieces_norm eta heta] using theta_summable.div_const ((k : ℝ)^2)
  unfold gCoeff
  apply (norm_tsum_le_tsum_norm hnorm).trans
  simp_rw [g_pieces_norm eta heta]
  rw [tsum_div_const,theta_tsum]

theorem gCoeff_summable_norm (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) :
    Summable (fun k => ‖gCoeff eta k‖) := by
  apply (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact gCoeff_bound eta heta k

theorem g_boundary_converges (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun n => partialSum (gCoeff eta) n z) atTop (𝓝 (∑' k : ℕ, gCoeff eta k*z^k)) := by
  have hs : Summable (fun k => gCoeff eta k*z^k) := (gCoeff_summable_norm eta heta).of_norm_bounded (fun k => by rw [norm_mul,norm_pow,hz,one_pow,mul_one])
  exact hs.hasSum.tendsto_sum_nat

theorem g_boundary_uniform_bound (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) :
    ∃ B : ℝ, ∀ z : ℂ, ‖z‖ = 1 → ∀ n, ‖partialSum (gCoeff eta) n z‖ ≤ B := by
  refine ⟨∑' k, ‖gCoeff eta k‖,?_⟩
  intro z hz n
  unfold partialSum
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul,norm_pow,hz,one_pow,mul_one]
  exact (gCoeff_summable_norm eta heta).sum_le_tsum _ (fun _ _ => norm_nonneg _)

def fCoeff (eta : ℕ → ℂ) (k : ℕ) : ℂ := pCoeff k+gCoeff eta k

theorem f_partial_add (eta : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    partialSum (fCoeff eta) n z = partialSum pCoeff n z + partialSum (gCoeff eta) n z := by
  simp only [partialSum,fCoeff,add_mul,Finset.sum_add_distrib]

/-- Actual p+g Taylor sums converge at every point of the circle. -/
theorem f_boundary_converges (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun n => partialSum (fCoeff eta) n z) atTop
      (𝓝 (pValue z+(∑' k : ℕ, gCoeff eta k*z^k))) := by
  simpa only [f_partial_add] using (p_boundary_converges z hz).add (g_boundary_converges eta heta z hz)

theorem f_pointwise_bounded (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ M : ℝ, ∀ n, ‖partialSum (fCoeff eta) n z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ (f_boundary_converges eta heta z hz)).exists_norm_le
  exact ⟨M,fun n => hM _ ⟨n,rfl⟩⟩

/-- But these very Taylor sums have no common bound on the spike centers.
Every center has angle in (0,1/2], hence these points are in the manuscript's
closed arc of angles 0 <= x <= 1. -/
theorem f_not_uniformly_bounded (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) :
    ¬ ∃ M : ℝ, ∀ j n, ‖partialSum (fCoeff eta) n (center j)‖ ≤ M := by
  rintro ⟨M,hM⟩
  obtain ⟨B,hB⟩ := g_boundary_uniform_bound eta heta
  have hP (j n : ℕ) : ‖partialSum pCoeff n (center j)‖ ≤ M+B := by
    have he : partialSum pCoeff n (center j) = partialSum (fCoeff eta) n (center j)-partialSum (gCoeff eta) n (center j) := by rw [f_partial_add,add_sub_cancel_right]
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hM j n) (hB _ (center_norm j) n))
  have hsp (j : ℕ) : (2 : ℝ)^(j+1) ≤ M+B :=
    (p_boundary_spikes j).trans ((Complex.re_le_norm _).trans (le_of_tendsto (p_boundary_converges (center j) (center_norm j)).norm (Eventually.of_forall (hP j))))
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ)^(j+1)) atTop atTop := by
    simpa only [pow_succ] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).atTop_mul_const (by norm_num : 0 < (2 : ℝ))
  obtain ⟨j,hj⟩ := (hpow.eventually (eventually_gt_atTop (M+B))).exists
  exact (not_lt_of_ge (hsp j)) hj

end Ransford.Example

#print axioms Ransford.Example.boundary_majorant_summable
#print axioms Ransford.Example.p_partial_exchange
#print axioms Ransford.Example.p_boundary_converges
#print axioms Ransford.Example.p_boundary_spikes

#print axioms Ransford.Example.gCoeff_summable_norm
#print axioms Ransford.Example.g_boundary_uniform_bound
#print axioms Ransford.Example.f_boundary_converges
#print axioms Ransford.Example.f_pointwise_bounded
#print axioms Ransford.Example.f_not_uniformly_bounded
