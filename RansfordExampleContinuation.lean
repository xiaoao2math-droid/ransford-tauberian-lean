import RansfordExampleAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Set Filter Complex Metric
open scoped Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
namespace Ransford.Example

def ExtendsAt (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ r > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z r) ∧
    ∀ w ∈ ball z r, ‖w‖ < 1 → H w = f w

def fValue (eta : ℕ → ℂ) (z : ℂ) : ℂ := pValue z + series (gCoeff eta) z

theorem euler_holomorphic {U : Set ℂ} {H : ℂ → ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H U) : DifferentiableOn ℂ (euler H) U :=
  differentiableOn_id.mul (hH.deriv hU)

theorem euler_congr {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (heq : EqOn f g U) :
    EqOn (euler f) (euler g) U := by
  intro z hz
  have h : f =ᶠ[𝓝 z] g := (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).mono heq
  unfold euler
  rw [h.deriv_eq]

theorem series_holomorphic (a : ℕ → ℂ) (C : ℝ) (hC : ∀ n, ‖a n‖ ≤ C) :
    DifferentiableOn ℂ (series a) (ball 0 1) := fun z hz =>
  ((euler_series a C hC z (mem_ball_zero_iff.mp hz)).1.differentiableAt).differentiableWithinAt

/-- If the second Euler derivative extends across the ball, the original
function extends there by two ordinary primitives. -/
theorem extend_from_euler2 (a : ℕ → ℂ) (C C' : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C) (_ha' : ∀ n, ‖eulerCoeff a n‖ ≤ C')
    (x : ℂ) (hx : ‖x‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/2) (Q : ℂ → ℂ)
    (hQ : DifferentiableOn ℂ Q (ball x r))
    (heq : ∀ z ∈ ball x r, ‖z‖ < 1 → Q z = euler (euler (series a)) z) :
    ExtendsAt (series a) x := by
  let W := ball x r
  let D := ball (0 : ℂ) 1
  let U := W ∩ D
  have hW : IsOpen W := isOpen_ball
  have hD : IsOpen D := isOpen_ball
  have hU : IsOpen U := hW.inter hD
  have hcU : IsPreconnected U := ((convex_ball x r).inter (convex_ball 0 1)).isPreconnected
  have hne (z : ℂ) (hz : z ∈ W) : z ≠ 0 := by
    intro he
    subst z
    have h := mem_ball.mp hz
    rw [dist_comm,dist_zero_right,hx] at h
    linarith
  have hU_ne : U.Nonempty := by
    let z := (1-r/2 : ℝ) • x
    have hr' : 0 < 1-r/2 := by linarith
    refine ⟨z,?_⟩
    constructor
    · change dist z x < r
      rw [dist_eq_norm,show z-x = (-r/2 : ℝ) • x by dsimp [z]; push_cast; ring,
        norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith : -r/2<0),hx,mul_one]
      linarith
    · change z ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      dsimp [z]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr',hx,mul_one]
      linarith
  obtain ⟨z₀,hz₀⟩ := hU_ne
  let A := fun z => Q z/z
  have hA : DifferentiableOn ℂ A W := hQ.div differentiableOn_id hne
  obtain ⟨P,hPzero,hP⟩ := hA.isExactOn_ball.with_val_at z₀ (euler (series a) z₀)
  have hPh : DifferentiableOn ℂ P W := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  have heul : DifferentiableOn ℂ (euler (series a)) D := euler_holomorphic hD (series_holomorphic a C ha)
  have hPD : EqOn P (euler (series a)) U := by
    apply hU.eqOn_of_deriv_eq hcU (hPh.mono inter_subset_left) (heul.mono inter_subset_right) ?_ hz₀ hPzero
    intro z hz
    rw [(hP z hz.1).deriv]
    change Q z / z = _
    rw [heq z hz.1 (mem_ball_zero_iff.mp hz.2)]
    unfold euler
    field_simp [hne z hz.1]
  let B := fun z => P z/z
  have hB : DifferentiableOn ℂ B W := hPh.div differentiableOn_id hne
  obtain ⟨H,hHval,hH⟩ := hB.isExactOn_ball.with_val_at z₀ (series a z₀)
  have hHh : DifferentiableOn ℂ H W := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have heH : EqOn H (series a) U := by
    apply hU.eqOn_of_deriv_eq hcU (hHh.mono inter_subset_left) ((series_holomorphic a C ha).mono inter_subset_right) ?_ hz₀ hHval
    intro z hz
    rw [(hH z hz.1).deriv]
    change P z / z = _
    rw [hPD hz]
    unfold euler
    field_simp [hne z hz.1]
  exact ⟨r,hr,H,hHh,fun z hz hn => heH ⟨hz,mem_ball_zero_iff.mpr hn⟩⟩

/-- Every denominator in the first geometric family has a uniform
strictly-positive lower bound on a small disk about a unit point other
than the accumulation point 1. -/
theorem p_denom_lower (x : ℂ) (hx : ‖x‖ = 1) (hx1 : x ≠ 1) :
    ∃ δ > 0, ∀ j, δ ≤ ‖1-pole j*x‖ := by
  let K := insert (1 : ℂ) (range pole)
  have hK : IsCompact K := pole_tendsto.isCompact_insert_range
  obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn (insert_nonempty _ _) (show ContinuousOn (fun t : ℂ => ‖1-t*x‖) K by fun_prop)
  have hd : 0 < ‖1-q*x‖ := by
    rcases mem_insert_iff.mp hq with he | he
    · rw [he,one_mul]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx1))
    · obtain ⟨j,rfl⟩ := he
      exact denom_pos j x hx.le
  exact ⟨_,hd,fun j => hmin (mem_insert_of_mem _ ⟨j,rfl⟩)⟩

theorem denom_local (q : ℕ → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1) (x : ℂ) (δ : ℝ) (_hδ : 0 < δ)
    (hlower : ∀ j, δ ≤ ‖1-q j*x‖) (j : ℕ) (z : ℂ) (hz : z ∈ ball x (δ/2)) :
    δ/2 ≤ ‖1-q j*z‖ := by
  have hn : ‖(1-q j*x)-(1-q j*z)‖ = ‖q j‖*‖z-x‖ := by
    rw [show (1-q j*x)-(1-q j*z) = q j*(z-x) by ring,norm_mul]
  have hdiff : ‖(1-q j*x)-(1-q j*z)‖ < δ/2 := by
    rw [hn]
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    exact (mul_le_of_le_one_left (norm_nonneg _) (hq j)).trans_lt hz'
  linarith [norm_sub_norm_le (1-q j*x) (1-q j*z),hlower j]

theorem p_extends_at (x : ℂ) (hx : ‖x‖ = 1) (hx1 : x ≠ 1) : ExtendsAt pValue x := by
  obtain ⟨δ,hδ,hδall⟩ := p_denom_lower x hx hx1
  let r := δ/2
  have hr : 0 < r := by positivity
  have hl (j : ℕ) (z : ℂ) (hz : z ∈ ball x r) : r ≤ ‖1-pole j*z‖ :=
    denom_local pole (fun j => by rw [pole_norm]; exact (radius_bounds j).2.le) x δ hδ hδall j z hz
  refine ⟨r,hr,pValue,?_,fun _ _ _ => rfl⟩
  unfold pValue
  apply differentiableOn_tsum_of_summable_norm (weight_summable.div_const r) ?_ isOpen_ball ?_
  · intro j
    have ha : DifferentiableOn ℂ (fun _ : ℂ => (weight j : ℂ)) (ball x r) := differentiableOn_const _
    have hb : DifferentiableOn ℂ (fun z : ℂ => 1-pole j*z) (ball x r) := by fun_prop
    exact ha.div hb (fun z hz => norm_pos_iff.mp (hr.trans_le (hl j z hz)))
  · intro j z hz
    have hw := weight_pos j
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
    exact div_le_div_of_nonneg_left hw.le hr (hl j z hz)

theorem rationalD2_extends_at (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1)
    (x : ℂ) (hx : ‖x‖ = 1) (hxE : x ∉ closure (range eta)) :
    ∃ r > 0, r ≤ 1/2 ∧ DifferentiableOn ℂ (rationalD2 eta) (ball x r) := by
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxE
  have hdall (j : ℕ) : d ≤ ‖1-star (eta j)*x‖ := by
    have hnorm : ‖1-star (eta j)*x‖ = ‖eta j-x‖ := by
      have he : eta j * (1-star (eta j)*x) = eta j-x := by
        rw [mul_sub,mul_one,← mul_assoc]
        change eta j - (eta j * conj (eta j))*x = eta j - x
        rw [Complex.mul_conj']; simp [heta]
      rw [← he,norm_mul,heta,one_mul]
    rw [hnorm]
    by_contra h
    have hball : eta j ∈ ball x d := mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_not_ge h)
    exact hsub hball (subset_closure ⟨j,rfl⟩)
  let r := min (d/2) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hl (j : ℕ) (z : ℂ) (hz : z ∈ ball x r) : r ≤ ‖1-star (eta j)*z‖ :=
    (min_le_left _ _).trans (denom_local (fun j => star (eta j)) (fun j => by rw [norm_star,heta]) x d hd hdall j z (ball_subset_ball (min_le_left _ _) hz))
  refine ⟨r,hr,hr1,?_⟩
  unfold rationalD2
  apply differentiableOn_tsum_of_summable_norm ((theta_summable.mul_right 2).div_const r) ?_ isOpen_ball ?_
  · intro j
    have ha : DifferentiableOn ℂ (fun z : ℂ => (theta j : ℂ)*(star (eta j)*z)) (ball x r) := by fun_prop
    have hb : DifferentiableOn ℂ (fun z : ℂ => 1-star (eta j)*z) (ball x r) := by fun_prop
    exact ha.div hb (fun z hz => norm_pos_iff.mp (hr.trans_le (hl j z hz)))
  · intro j z hz
    have ht := theta_pos j
    have hz' : ‖z‖ ≤ 2 := by
      have h := norm_sub_norm_le z x
      have hb := mem_ball.mp hz
      rw [hx] at h
      rw [dist_eq_norm] at hb
      linarith
    rw [norm_div,norm_mul,norm_mul,norm_star,heta,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz' ht.le) (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) hr (hl j z hz))

theorem g_extends_at (eta : ℕ → ℂ) (heta : ∀ j, ‖eta j‖ = 1)
    (x : ℂ) (hx : ‖x‖ = 1) (hxE : x ∉ closure (range eta)) :
    ExtendsAt (series (gCoeff eta)) x := by
  obtain ⟨r,hr,hr1,hQ⟩ := rationalD2_extends_at eta heta x hx hxE
  exact extend_from_euler2 _ 1 1 (gCoeff_le_one eta heta) (euler_gCoeff_le_one eta heta) x hx r hr hr1 _
    hQ (fun z _ hz => (euler2_identity eta heta z hz).symm)

end Ransford.Example

#print axioms Ransford.Example.extend_from_euler2
#print axioms Ransford.Example.p_extends_at
#print axioms Ransford.Example.g_extends_at
