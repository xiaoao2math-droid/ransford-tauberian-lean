import RansfordExampleContinuation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Filter Complex Metric MeasureTheory
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 800000
namespace Ransford.Example

theorem pCoeff_uniform_bound (k : ℕ) : ‖pCoeff k‖ ≤ ∑' j, weight j := by
  have hnorm (j : ℕ) : ‖(weight j : ℂ)*pole j^k‖ ≤ weight j := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j),norm_pow,pole_norm]
    exact mul_le_of_le_one_right (weight_pos j).le (pow_le_one₀ (by linarith [(radius_bounds j).1]) (radius_bounds j).2.le)
  have hs := weight_summable.of_norm_bounded (f := fun j => ‖(weight j : ℂ)*pole j^k‖) (fun j => by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hnorm j)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm weight_summable)

theorem pValue_eq_series (z : ℂ) (hz : ‖z‖ < 1) : pValue z = series pCoeff z := by
  have hmajor : Summable (fun j => 2*weight j/(1-‖z‖)) := (weight_summable.mul_left 2).div_const _
  have hlim (j : ℕ) : Tendsto (fun n : ℕ => (weight j : ℂ)*∑ k ∈ Finset.range n, (pole j*z)^k)
      atTop (𝓝 ((weight j : ℂ)/(1-pole j*z))) := by
    simpa only [div_eq_mul_inv] using ((hasSum_geometric_of_norm_lt_one (pole_mul_lt_one j z hz.le)).tendsto_sum_nat).const_mul (weight j : ℂ)
  have hbound (n j : ℕ) : ‖(weight j : ℂ)*∑ k ∈ Finset.range n, (pole j*z)^k‖ ≤ 2*weight j/(1-‖z‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j)]
    have hn : 1-‖z‖ ≤ ‖1-pole j*z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (pole j*z)
      rw [norm_one,norm_mul,pole_norm] at h
      have hp := mul_le_of_le_one_left (norm_nonneg z) (radius_bounds j).2.le
      linarith
    apply (mul_le_mul_of_nonneg_left (geometric_piece_bound _ (pole_mul_lt_one j z hz.le) n) (weight_pos j).le).trans
    rw [← mul_div_assoc,mul_comm (weight j) 2]
    exact div_le_div_of_nonneg_left (by have := weight_pos j; positivity) (sub_pos.mpr hz) hn
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hmajor hlim (Eventually.of_forall hbound)
  have hp : Tendsto (fun n => partialSum pCoeff n z) atTop (𝓝 (pValue z)) := h.congr (fun n => (p_partial_exchange z n).symm)
  have hs : Summable (fun k => pCoeff k*z^k) := ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (∑' j, weight j)).of_norm_bounded (fun k => by
    rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_right (pCoeff_uniform_bound k) (by positivity))
  exact tendsto_nhds_unique hp hs.hasSum.tendsto_sum_nat

theorem fValue_eq_series (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    fValue eta z = series (fCoeff eta) z := by
  have hp : Summable (fun k => pCoeff k*z^k) := ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (∑' j, weight j)).of_norm_bounded (fun k => by rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_right (pCoeff_uniform_bound k) (by positivity))
  have hg : Summable (fun k => gCoeff eta k*z^k) := (gCoeff_summable_norm eta heta).of_norm_bounded (fun k => by rw [norm_mul,norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le))
  unfold fValue
  rw [pValue_eq_series z hz]
  unfold series fCoeff
  simp_rw [add_mul]
  rw [hp.tsum_add hg]

theorem fCoeff_bound (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (k : ℕ) :
    ‖fCoeff eta k‖ ≤ (∑' j, weight j)+1 :=
  (norm_add_le _ _).trans (add_le_add (pCoeff_uniform_bound k) (gCoeff_le_one eta heta k))

theorem fValue_holomorphic (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) :
    DifferentiableOn ℂ (fValue eta) (ball 0 1) := by
  apply (series_holomorphic (fCoeff eta) _ (fCoeff_bound eta heta)).congr
  intro z hz
  exact fValue_eq_series eta heta z (mem_ball_zero_iff.mp hz)

theorem fCoeff_disk_summable (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k => ‖fCoeff eta k‖*r^k) := by
  apply ((summable_geometric_of_lt_one hr hr1).mul_left ((∑' j, weight j)+1)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))]
  exact mul_le_mul_of_nonneg_right (fCoeff_bound eta heta k) (pow_nonneg hr _)

theorem extends_add {f g : ℂ → ℂ} {x : ℂ} (hf : ExtendsAt f x) (hg : ExtendsAt g x) : ExtendsAt (fun z => f z+g z) x := by
  obtain ⟨r,hr,F,hF,hf⟩ := hf
  obtain ⟨s,hs,G,hG,hg⟩ := hg
  exact ⟨min r s,lt_min hr hs,fun z => F z+G z,
    (hF.mono (ball_subset_ball (min_le_left _ _))).add (hG.mono (ball_subset_ball (min_le_right _ _))),
    fun z hz hn => by dsimp; rw [hf z (ball_subset_ball (min_le_left _ _) hz) hn,hg z (ball_subset_ball (min_le_right _ _) hz) hn]⟩

theorem extends_sub {f g : ℂ → ℂ} {x : ℂ} (hf : ExtendsAt f x) (hg : ExtendsAt g x) : ExtendsAt (fun z => f z-g z) x := by
  obtain ⟨r,hr,F,hF,hf⟩ := hf
  obtain ⟨s,hs,G,hG,hg⟩ := hg
  exact ⟨min r s,lt_min hr hs,fun z => F z-G z,
    (hF.mono (ball_subset_ball (min_le_left _ _))).sub (hG.mono (ball_subset_ball (min_le_right _ _))),
    fun z hz hn => by dsimp; rw [hf z (ball_subset_ball (min_le_left _ _) hz) hn,hg z (ball_subset_ball (min_le_right _ _) hz) hn]⟩

theorem isOpen_regular (f : ℂ → ℂ) : IsOpen {x | ExtendsAt f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r,hr,H,hH,heq⟩ := hx
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  exact ⟨s,hs,H,hH.mono hsub,fun z hz hn => heq z (hsub hz) hn⟩

theorem g_singular_at_eta (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1) (j : ℕ) :
    ¬ ExtendsAt (series (gCoeff eta)) (eta j) := by
  rintro ⟨d,hd,H,hH,hagree⟩
  let W := ball (eta j) d
  let U := W ∩ ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have he : EqOn H (series (gCoeff eta)) U := fun z hz => hagree z hz.1 (mem_ball_zero_iff.mp hz.2)
  have hE2 := euler_congr hU (euler_congr hU he)
  have hH2 := euler_holomorphic isOpen_ball (euler_holomorphic isOpen_ball hH)
  have hH2c : ContinuousAt (euler (euler H)) (eta j) :=
    hH2.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hd))
  let r : ℕ → ℝ := fun n => 1-((n : ℝ)+2)⁻¹
  let z : ℕ → ℂ := fun n => (r n : ℂ)*eta j
  have hr0 (n : ℕ) : 0 ≤ r n := by
    dsimp [r]; apply sub_nonneg.mpr; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr1 (n : ℕ) : r n < 1 := by dsimp [r]; exact sub_lt_self _ (by positivity)
  have hr : Tendsto r atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ)+2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    unfold r
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hzr : Tendsto z atTop (𝓝 (eta j)) := by
    have hc : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 1) := by
      simpa only [Complex.ofReal_one,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    unfold z; simpa only [one_mul] using hc.mul_const (eta j)
  have hzD (n : ℕ) : z n ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp [z]; rw [norm_mul,heta,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr0 n)]
    exact hr1 n
  have hlim : Tendsto (fun n => (euler (euler H) (z n)).re) atTop (𝓝 ((euler (euler H) (eta j)).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hH2c.tendsto.comp hzr)
  let L := (euler (euler H) (eta j)).re
  have hbig : Tendsto (fun n : ℕ => theta j*((n : ℝ)+1)-1/2) atTop atTop := by
    have h0 := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(1/2 : ℝ)) (h0.const_mul_atTop (theta_pos j))
  obtain ⟨n,hn,hzW,hg⟩ := ((hbig.eventually (eventually_gt_atTop (L+1))).and
    ((hzr.eventually (isOpen_ball.mem_nhds (mem_ball_self hd))).and (hlim.eventually (gt_mem_nhds (show L < L+1 by linarith))))).exists
  have hSp := rationalD2_spike eta heta j (r n) (hr0 n) (hr1 n)
  have hident := euler2_identity eta heta (z n) (mem_ball_zero_iff.mp (hzD n))
  have hmatch : euler (euler H) (z n) = rationalD2 eta (z n) :=
    (hE2 ⟨hzW,hzD n⟩).trans hident
  have hrad : theta j*r n/(1-r n) = theta j*((n : ℝ)+1) := by
    dsimp [r]
    have hn2 : (n : ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrad] at hSp
  change theta j*((n : ℝ)+1)-1/2 ≤ (rationalD2 eta (z n)).re at hSp
  rw [← hmatch] at hSp
  change (euler (euler H) (z n)).re < L+1 at hg
  linarith

theorem f_singular_at_eta (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1)
    (hne : ∀ j, eta j ≠ 1) (j : ℕ) : ¬ ExtendsAt (fValue eta) (eta j) := by
  intro h
  have h' := extends_sub h (p_extends_at (eta j) (heta j) (hne j))
  have he : (fun z => fValue eta z - pValue z) = series (gCoeff eta) := by
    funext z; unfold fValue; ring
  rw [he] at h'
  exact g_singular_at_eta eta heta j h'

/-- No larger disk can support the same coefficient series; together
with absolute convergence at all radii strictly below one this gives
the exact radius of convergence. -/
theorem f_exact_radius_one (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1)
    (hne : ∀ j, eta j ≠ 1) :
    ¬ ∃ r : ℝ, 1 < r ∧ Summable (fun k => ‖fCoeff eta k‖*r^k) := by
  rintro ⟨r,hr,hs⟩
  have hhol : DifferentiableOn ℂ (series (fCoeff eta)) (ball 0 r) := by
    unfold series
    apply differentiableOn_tsum_of_summable_norm hs (fun _ => by fun_prop) isOpen_ball
    intro k z hz
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _) (norm_nonneg _)
  let d := (r-1)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hsub : ball (eta 0) d ⊆ ball (0 : ℂ) r := by
    intro z hz
    have hn := norm_sub_norm_le z (eta 0)
    rw [heta] at hn
    have h := mem_ball.mp hz
    rw [dist_eq_norm] at h
    apply mem_ball_zero_iff.mpr
    dsimp [d] at h
    linarith
  exact f_singular_at_eta eta heta hne 0 ⟨d,hd,series (fCoeff eta),hhol.mono hsub,
    fun z _ hz => (fValue_eq_series eta heta z hz).symm⟩

/-- Exact characterization of the unit-circle singular set as the
closure of the dense spike sequence, including the accumulation point 1. -/
theorem f_exact_singular_set (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1)
    (hne : ∀ j, eta j ≠ 1) (h1 : (1 : ℂ) ∈ closure (range eta)) (z : ℂ) (hz : ‖z‖ = 1) :
    (¬ ExtendsAt (fValue eta) z) ↔ z ∈ closure (range eta) := by
  constructor
  · intro h
    by_contra hzE
    have hz1 : z ≠ 1 := fun he => hzE (he.symm ▸ h1)
    exact h (extends_add (p_extends_at z hz hz1) (g_extends_at eta heta z hz hzE))
  · intro hzE
    have hc : IsClosed {x | ¬ ExtendsAt (fValue eta) x} := (isOpen_regular (fValue eta)).isClosed_compl
    exact (closure_minimal (fun x hx => by obtain ⟨j,rfl⟩ := hx; exact f_singular_at_eta eta heta hne j) hc) hzE

def anglePoint (x : ℝ) : ℂ := Complex.exp (Complex.I*(x : ℂ))
def arc : Set ℂ := anglePoint '' Icc (0 : ℝ) 1

theorem anglePoint_norm (x : ℝ) : ‖anglePoint x‖ = 1 := by
  unfold anglePoint; rw [Complex.norm_exp]; simp [Complex.mul_re]
theorem anglePoint_ne_one (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : anglePoint x ≠ 1 := by
  have h := (le_abs_self (x-Real.sin x)).trans (Real.abs_sub_sin_le x)
  rw [abs_of_pos hx] at h
  have hc : x^3 ≤ x := by
    calc
      x^3 = x*x*x := by ring
      _ ≤ x*1*1 := by gcongr
      _ = x := by ring
  have hs : 0 < Real.sin x := by linarith
  have he : (anglePoint x).im = Real.sin x := by unfold anglePoint; simp [Complex.exp_im,Complex.mul_re,Complex.mul_im]
  intro h1
  rw [h1,Complex.one_im] at he
  linarith

theorem exists_dense_arc_sequence :
    ∃ eta : ℕ → ℂ, (∀ j, ‖eta j‖ = 1) ∧ (∀ j, eta j ≠ 1) ∧ closure (range eta) = arc := by
  let J := Ioc (0 : ℝ) 1
  let _ : Nonempty J := ⟨⟨1,by change (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1; norm_num⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq J
  let eta : ℕ → ℂ := fun n => anglePoint (u n)
  have hc : Continuous anglePoint := by unfold anglePoint; fun_prop
  have hsub : J ⊆ closure (range (fun n => ((u n : J) : ℝ))) := by
    have h := image_closure_subset_closure_image (s := range u) (continuous_subtypeVal : Continuous (fun x : J => (x : ℝ)))
    rw [hu.closure_range,image_univ,Subtype.range_coe_subtype] at h
    change J ⊆ closure (Subtype.val '' range u) at h
    rwa [← range_comp] at h
  have hclosure : Icc (0 : ℝ) 1 ⊆ closure (range (fun n => ((u n : J) : ℝ))) := by
    rw [← closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    exact closure_minimal hsub isClosed_closure
  have hArc : IsCompact arc := isCompact_Icc.image hc
  refine ⟨eta,fun j => anglePoint_norm _,fun j => anglePoint_ne_one _ (u j).2.1 (u j).2.2,?_⟩
  apply le_antisymm
  · apply closure_minimal _ hArc.isClosed
    rintro _ ⟨j,rfl⟩
    exact ⟨u j,⟨(u j).2.1.le,(u j).2.2⟩,rfl⟩
  · have h := image_closure_subset_closure_image (s := range (fun n => ((u n : J) : ℝ))) hc
    rw [← range_comp] at h
    exact (image_mono hclosure).trans h

/-- The actual p+g example: singular set is exactly the closed arc of
length one in angular coordinates, all Taylor partial sums converge at
every boundary point, but no single bound works on that arc. -/
theorem positive_measure_example :
    ∃ eta : ℕ → ℂ,
      DifferentiableOn ℂ (fValue eta) (ball 0 1) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k => ‖fCoeff eta k‖*r^k)) ∧
      (¬ ∃ r : ℝ, 1 < r ∧ Summable (fun k => ‖fCoeff eta k‖*r^k)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ((¬ ExtendsAt (fValue eta) z) ↔ z ∈ arc)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → fValue eta z = series (fCoeff eta) z) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∃ v : ℂ, Tendsto (fun n => partialSum (fCoeff eta) n z) atTop (𝓝 v)) ∧
      (¬ ∃ M : ℝ, ∀ z ∈ arc, ∀ n, ‖partialSum (fCoeff eta) n z‖ ≤ M) ∧
      (volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ¬ ExtendsAt (fValue eta) (anglePoint x)} = 1) := by
  obtain ⟨eta,heta,hne,hclosure⟩ := exists_dense_arc_sequence
  have h1 : (1 : ℂ) ∈ closure (range eta) := by
    rw [hclosure]
    exact ⟨0,by simp,by simp [anglePoint]⟩
  have hexact (z : ℂ) (hz : ‖z‖ = 1) : (¬ ExtendsAt (fValue eta) z) ↔ z ∈ arc := by
    rw [← hclosure]; exact f_exact_singular_set eta heta hne h1 z hz
  refine ⟨eta,fValue_holomorphic eta heta,fCoeff_disk_summable eta heta,f_exact_radius_one eta heta hne,hexact,fun z hz => fValue_eq_series eta heta z hz,?_,?_,?_⟩
  · intro z hz
    exact ⟨_,f_boundary_converges eta heta z hz⟩
  · rintro ⟨M,hM⟩
    apply f_not_uniformly_bounded eta heta
    refine ⟨M,fun j n => hM (center j) ?_ n⟩
    exact ⟨theta j,⟨(theta_pos j).le,(theta_le_half j).trans (by norm_num)⟩,rfl⟩
  · have he : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ¬ ExtendsAt (fValue eta) (anglePoint x)} = Icc (0 : ℝ) 1 := by
      ext x
      exact ⟨And.left,fun hx => ⟨hx,(hexact _ (anglePoint_norm x)).mpr ⟨x,hx,rfl⟩⟩⟩
    rw [he,Real.volume_Icc]
    norm_num

end Ransford.Example

#print axioms Ransford.Example.pValue_eq_series
#print axioms Ransford.Example.fValue_eq_series
#print axioms Ransford.Example.g_singular_at_eta
#print axioms Ransford.Example.f_exact_singular_set
#print axioms Ransford.Example.exists_dense_arc_sequence
#print axioms Ransford.Example.positive_measure_example

#print axioms Ransford.Example.fValue_holomorphic
#print axioms Ransford.Example.fCoeff_disk_summable

#print axioms Ransford.Example.f_exact_radius_one
