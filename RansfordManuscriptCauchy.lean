import RansfordManuscriptCorollary
import Mathlib.Analysis.Analytic.OfScalars

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators NNReal
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem original_hol (a : ℕ → ℂ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k)) :
    DifferentiableOn ℂ (F a 0) (ball 0 1) := by
  intro z hz
  have hzr : ‖z‖ < 1 := by simpa using hz
  let r := (‖z‖+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr' : z ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]; dsimp [r]; linarith
  have hd : DifferentiableOn ℂ (F a 0) (ball 0 r) := by
    change DifferentiableOn ℂ (fun w => ∑' k : ℕ, a (0+k)*w^k) _
    apply differentiableOn_tsum_of_summable_norm (hs r hr.le hr1) (fun k => by fun_prop) isOpen_ball
    intro k w hw
    simp only [zero_add,norm_mul,norm_pow]
    have hw' : ‖w‖ ≤ r := (show ‖w‖ < r by simpa using hw).le
    gcongr
  exact (hd z hzr').differentiableAt (isOpen_ball.mem_nhds hzr') |>.differentiableWithinAt

/-- Two open balls centered in the closed unit disk, when they intersect,
have an intersection point in the open unit disk. -/
theorem overlap_meets_disk (c d : ℂ) (hc : c ∈ closedBall 0 1) (hd : d ∈ closedBall 0 1)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hne : (ball c r ∩ ball d s).Nonempty) :
    (ball c r ∩ ball d s ∩ ball (0 : ℂ) 1).Nonempty := by
  have hdist := dist_lt_add_of_nonempty_ball_inter_ball hne
  let α := s/(r+s)
  let β := r/(r+s)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hsum : α+β = 1 := by dsimp [α,β]; field_simp; ring
  let w : ℂ := α • c + β • d
  have hwK : w ∈ closedBall 0 1 := (convex_closedBall (0 : ℂ) 1) hc hd hα hβ hsum
  have hcst : (α : ℂ)+(β : ℂ) = 1 := by exact_mod_cast hsum
  have hcw : w-c = (β : ℂ) * (d-c) := by
    change (α : ℂ)*c + (β : ℂ)*d - c = _
    calc
      _ = ((α : ℂ)+(β : ℂ))*c + (β : ℂ)*(d-c)-c := by ring
      _ = _ := by rw [hcst,one_mul]; ring
  have hdw : w-d = (α : ℂ) * (c-d) := by
    change (α : ℂ)*c + (β : ℂ)*d - d = _
    calc
      _ = ((α : ℂ)+(β : ℂ))*d + (α : ℂ)*(c-d)-d := by ring
      _ = _ := by rw [hcst,one_mul]; ring
  have hwc : w ∈ ball c r := by
    rw [mem_ball,dist_eq_norm,hcw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hβ]
    rw [← dist_eq_norm,dist_comm]
    dsimp [β]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hdist hr
  have hwd : w ∈ ball d s := by
    rw [mem_ball,dist_eq_norm,hdw,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα,← dist_eq_norm]
    dsimp [α]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hdist hs
  have hcl : w ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
  rw [mem_closure_iff_frequently] at hcl
  exact (hcl.and_eventually ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwc,hwd⟩)).exists.imp
    (fun z hz => ⟨hz.2,hz.1⟩)

/-- Holomorphic continuation through every point of the circle yields a
single holomorphic continuation to a neighborhood of the closed disk. -/
theorem all_regular_extension (a : ℕ → ℂ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (hregular : ∀ x : Ransford.Support.Angle, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
        DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    ∃ R > (1 : ℝ), ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (closedBall 0 R) ∧
      ∀ z ∈ ball 0 1, H z = F a 0 z := by
  classical
  let K := closedBall (0 : ℂ) 1
  have hloc (x : K) : ∃ r > (0 : ℝ), ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (x : ℂ) r) ∧
      ∀ z ∈ ball (x : ℂ) r, ‖z‖ < 1 → H z = F a 0 z := by
    have hxnorm : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    by_cases hx : ‖(x : ℂ)‖ < 1
    · obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball (x : ℂ) (show (x : ℂ) ∈ ball 0 1 by simpa using hx)
      exact ⟨r,hr,F a 0,(original_hol a hs).mono hsub,fun _ _ _ => rfl⟩
    · have he : ‖(x : ℂ)‖ = 1 := le_antisymm hxnorm (not_lt.mp hx)
      let y : Ransford.Support.Angle := ((Complex.arg (x : ℂ)) : Ransford.Support.Angle)
      have hey : ζ y = (x : ℂ) := by
        have h := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
        rw [he, ofReal_one, one_mul] at h
        change unitChar (((Complex.arg (x : ℂ)) : ℝ) : Ransford.Support.Angle) = _
        have heq := angleExp_real_char ((Complex.arg (x : ℂ)) : ℂ) (by simp)
        simp only [Complex.ofReal_re] at heq
        rw [← heq]
        simpa [angleExp,mul_comm] using h
      obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hregular y
      rw [hey] at hxW
      obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW (x : ℂ) hxW
      exact ⟨r,hr,H,hH.mono hrW,fun z hz => hagree z (hrW hz)⟩
  choose r hr H hH hagree using hloc
  let U := ⋃ x : K, ball (x : ℂ) (r x)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hKU : K ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  have hcompatible (x y : K) : EqOn (H x) (H y) (ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)) := by
    intro z hz
    let V := ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)
    have hV : IsOpen V := isOpen_ball.inter isOpen_ball
    obtain ⟨w,hwV,hwD⟩ := overlap_meets_disk x y x.2 y.2 (r x) (r y) (hr x) (hr y) ⟨z,hz⟩
    have hpre : IsPreconnected V :=
      ((convex_ball (x : ℂ) (r x)).inter (convex_ball (y : ℂ) (r y))).isPreconnected
    have h₁ := ((hH x).mono (show V ⊆ ball (x : ℂ) (r x) from inter_subset_left)).analyticOnNhd hV
    have h₂ := ((hH y).mono (show V ⊆ ball (y : ℂ) (r y) from inter_subset_right)).analyticOnNhd hV
    have he : H x =ᶠ[𝓝 w] H y := by
      filter_upwards [(hV.inter isOpen_ball).mem_nhds ⟨hwV,hwD⟩] with u hu
      have huD : ‖u‖ < 1 := by simpa using hu.2
      exact (hagree x u hu.1.1 huD).trans (hagree y u hu.1.2 huD).symm
    exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hpre hwV he hz
  let G : ℂ → ℂ := fun z => if h : ∃ x : K, z ∈ ball (x : ℂ) (r x) then H h.choose z else 0
  have hG (x : K) (z : ℂ) (hz : z ∈ ball (x : ℂ) (r x)) : G z = H x z := by
    have hex : ∃ y : K, z ∈ ball (y : ℂ) (r y) := ⟨x,hz⟩
    dsimp only [G]; rw [dite_eq_left hex]
    exact hcompatible hex.choose x ⟨hex.choose_spec,hz⟩
  have hGhol : DifferentiableOn ℂ G U := by
    intro z hz
    obtain ⟨x,hzx⟩ := mem_iUnion.mp hz
    have hdiff := (hH x z hzx).differentiableAt (isOpen_ball.mem_nhds hzx)
    have he : G =ᶠ[𝓝 z] H x := by
      filter_upwards [isOpen_ball.mem_nhds hzx] with w hw
      exact hG x w hw
    exact (hdiff.congr_of_eventuallyEq he).differentiableWithinAt
  obtain ⟨δ,hδ,hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hKU
  have hsub : closedBall (0 : ℂ) (1+δ) ⊆ U := by
    rw [add_comm, ← cthickening_closedBall hδ.le (by norm_num : (0:ℝ) ≤ 1) (0:ℂ)]
    exact hδU
  refine ⟨1+δ,by linarith,G,hGhol.mono hsub,?_⟩
  intro z hz
  have hzK : z ∈ K := ball_subset_closedBall hz
  let x : K := ⟨z,hzK⟩
  rw [hG x z (mem_ball_self (hr x))]
  exact hagree x z (mem_ball_self (hr x)) (by simpa using hz)

/-- Identify the original Taylor coefficients with the Cauchy power
series of a holomorphic continuation to an enlarged disk. -/
theorem cauchy_coeff_bound (a : ℕ → ℂ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (R : ℝ≥0) (hR : 1 < (R : ℝ)) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (closedBall 0 R))
    (hagree : ∀ z ∈ ball 0 1, H z = F a 0 z) :
    ∃ B : ℝ, ∀ n, ‖a n‖ ≤ B * ((R : ℝ)⁻¹)^n := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hp : HasFPowerSeriesOnBall (F a 0) p 0 (1/2 : ℝ≥0) := by
    refine ⟨?_,by norm_num,?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      simp only [p, FormalMultilinearSeries.ofScalars_norm]
      exact_mod_cast hs (1/2) (by norm_num) (by norm_num)
    · intro y hy
      rw [Metric.eball_coe] at hy
      have hy' : ‖y‖ < 1 := (mem_ball_zero_iff.mp hy).trans (by norm_num)
      have hsum : Summable (fun k : ℕ => a k * y^k) := by
        apply (hs ‖y‖ (norm_nonneg y) hy').of_norm_bounded
        intro k
        rw [norm_mul,norm_pow]
      simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,F] using hsum.hasSum
  have hHP : HasFPowerSeriesAt H p 0 := by
    apply hp.hasFPowerSeriesAt.congr
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 1)] with z hz
    exact (hagree z hz).symm
  have hCP := (hH.hasFPowerSeriesOnBall (by exact_mod_cast (show (0:ℝ) < R by linarith)) : HasFPowerSeriesOnBall H (cauchyPowerSeries H 0 R) 0 R)
  have he : p = cauchyPowerSeries H 0 R := hHP.eq_formalMultilinearSeries hCP.hasFPowerSeriesAt
  refine ⟨(2*Real.pi)⁻¹ * ∫ θ : ℝ in 0..2*Real.pi, ‖H (circleMap 0 R θ)‖,?_⟩
  intro n
  rw [← FormalMultilinearSeries.ofScalars_norm ℂ a n]
  change ‖p n‖ ≤ _
  rw [he]
  simpa only [abs_of_nonneg R.coe_nonneg] using norm_cauchyPowerSeries_le H 0 R n

theorem coefficient_decay_cauchy (a : ℕ → ℂ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (hregular : ∀ x : Ransford.Support.Angle, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨R,hR,H,hH,hagree⟩ := all_regular_extension a hs hregular
  lift R to ℝ≥0 using (by linarith : 0 ≤ R)
  obtain ⟨B,hB⟩ := cauchy_coeff_bound a hs R hR H hH hagree
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => B * ((R : ℝ)⁻¹)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr R.coe_nonneg)
      (inv_lt_one_of_one_lt₀ hR)).const_mul B
  exact squeeze_zero (fun n => norm_nonneg _) hB ht

end Ransford.Manuscript
#print axioms Ransford.Manuscript.original_hol
#print axioms Ransford.Manuscript.overlap_meets_disk
#print axioms Ransford.Manuscript.all_regular_extension

#print axioms Ransford.Manuscript.cauchy_coeff_bound
#print axioms Ransford.Manuscript.coefficient_decay_cauchy
