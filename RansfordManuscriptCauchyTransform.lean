import RansfordManuscriptCauchy

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

theorem circle_char_exp (x : ℝ) :
    ζ (x : Ransford.Support.Angle) = Complex.exp (Complex.I*(x : ℂ)) := by
  exact (angleExp_real_char (x : ℂ) (by simp)).symm

def cauchyTransform (b : ℤ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then rightF b z else if 1 < ‖z‖ then -rightP b z
  else limUnder (𝓝[>] (0 : ℝ)) (fun t => rightF b ((Real.exp (-t) : ℂ)*z))

theorem cauchyTransform_inside (b : ℤ → ℂ) (z : ℂ) (hz : ‖z‖ < 1) :
    cauchyTransform b z = rightF b z := by simp [cauchyTransform,hz]

theorem cauchyTransform_outside (b : ℤ → ℂ) (z : ℂ) (hz : 1 < ‖z‖) :
    cauchyTransform b z = -rightP b z := by simp [cauchyTransform,hz,not_lt.mpr hz.le]

theorem cauchyTransform_kernel (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyTransform b z = pairing b (kernelTest z hz) := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [cauchyTransform_inside b z h]
    exact (kernel_pair_inside b C hb z h).symm
  · rw [cauchyTransform_outside b z h]
    exact (kernel_pair_outside b C hb z h).symm

theorem cauchyTransform_local_eq (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (x : Ransford.Support.Angle) (hx : x ∉ support b) :
    ∃ r > (0 : ℝ), ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball (ζ x) r) ∧
       EqOn (cauchyTransform b) Q (ball (ζ x) r) := by
  obtain ⟨r,hr,Q,hQ,hker⟩ := local_cauchy_continuation b C hb x hx
  refine ⟨r,hr,Q,hQ,?_⟩
  intro z hz
  by_cases h : ‖z‖ = 1
  · have hcont : Continuous (fun t : ℝ => (Real.exp (-t) : ℂ)*z) := by fun_prop
    have ht : Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)*z) (𝓝[>] 0) (𝓝 z) := by
      simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hQt := (hQ.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp ht
    have hlim : Tendsto (fun t : ℝ => rightF b ((Real.exp (-t) : ℂ)*z)) (𝓝[>] 0) (𝓝 (Q z)) := by
      apply hQt.congr'
      filter_upwards [ht.eventually (isOpen_ball.mem_nhds hz),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htz ht
      have hn : ‖(Real.exp (-t) : ℂ)*z‖ < 1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),h,mul_one,Real.exp_lt_one_iff]
        exact neg_lt_zero.mpr ht
      change Q ((Real.exp (-t) : ℂ)*z) = _
      rw [hker _ htz hn.ne, kernel_pair_inside b C hb _ hn]
    simp only [cauchyTransform,h,lt_self_iff_false,ite_false]
    exact hlim.limUnder_eq
  · rw [cauchyTransform_kernel b C hb z h]
    exact (hker z hz h).symm

/-- The full planar Cauchy transform in Lemma 2.1. -/
theorem cauchyTransform_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (cauchyTransform b) (ζ '' (support b))ᶜ := by
  intro z hz
  by_cases h : ‖z‖ = 1
  · let x : Ransford.Support.Angle := (Complex.arg z : Ransford.Support.Angle)
    have hxz : ζ x = z := by
      have he := Complex.norm_mul_exp_arg_mul_I z
      rw [h,ofReal_one,one_mul] at he
      change ζ (Complex.arg z : Ransford.Support.Angle) = _
      rw [circle_char_exp]
      simpa [mul_comm] using he
    have hx : x ∉ support b := fun hx => hz ⟨x,hx,hxz⟩
    obtain ⟨r,hr,Q,hQ,he⟩ := cauchyTransform_local_eq b C hb x hx
    have hzb : z ∈ ball (ζ x) r := by rw [hxz]; exact mem_ball_self hr
    have hd := (hQ z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
    exact he hw
  · rcases lt_or_gt_of_ne h with h | h
    · have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using h
      have hd := (rightF_hol b C hb z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
      apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
      exact cauchyTransform_inside b w (by simpa using hw)
    · have hset : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hd := (rightP_hol b C hb z h).differentiableAt (hset.mem_nhds h)
      apply (hd.neg.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hset.mem_nhds h] with w hw
      exact cauchyTransform_outside b w hw

/-- Main support and gluing statement in Lemma 2.1, expressed with the
true planar Cauchy transform (rather than only its angular lift). -/
theorem lemma_2_1 (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (E : Set Ransford.Support.Angle)
    (hregular : ∀ x ∉ E, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
      DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    support b ⊆ E ∧ DifferentiableOn ℂ (cauchyTransform b) (ζ '' (support b))ᶜ ∧
      (∀ z (hz : ‖z‖ ≠ 1), cauchyTransform b z = pairing b (kernelTest z hz)) ∧
      (∀ z, ‖z‖ < 1 → cauchyTransform b z = rightF b z) ∧
      (∀ z, 1 < ‖z‖ → cauchyTransform b z = -rightP b z) := by
  refine ⟨?_,cauchyTransform_hol b C hb,cauchyTransform_kernel b C hb,
    cauchyTransform_inside b,cauchyTransform_outside b⟩
  intro x hx
  by_contra hxE
  obtain ⟨W,H,hW,hxW,hH,hAgree⟩ := hregular x hxE
  exact Set.disjoint_left.mp (right_support_not_regular a b C ha ns hns hlim W hW H hH.continuousOn hAgree) hxW hx

/-- The function G(w)=C(e^{iw}) in the manuscript's Lemma 3.1. -/
theorem cauchy_angle_hol (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) :
    DifferentiableOn ℂ (cauchyTransform b ∘ angleExp)
      {w : ℂ | w.im ≠ 0 ∨ (w.re : Ransford.Support.Angle) ∉ support b} := by
  apply (cauchyTransform_hol b C hb).comp angleExp_differentiable.differentiableOn
  intro w hw
  rintro ⟨x,hx,he⟩
  have hn : ‖angleExp w‖ = 1 := he ▸ char_norm x
  rw [angleExp_norm,Real.exp_eq_one_iff] at hn
  have him : w.im = 0 := neg_eq_zero.mp hn
  rcases hw with h | h
  · exact h him
  · rw [angleExp_real_char w him] at he
    have hxe := unitChar_injective he
    exact h (hxe ▸ hx)

theorem cauchy_angle_up (b : ℤ → ℂ) (w : ℂ) (hw : 0 < w.im) :
    (cauchyTransform b ∘ angleExp) w = rightF b (angleExp w) :=
  cauchyTransform_inside b _ (by rw [angleExp_norm,Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hw)

theorem cauchy_angle_down (b : ℤ → ℂ) (w : ℂ) (hw : w.im < 0) :
    (cauchyTransform b ∘ angleExp) w = -rightP b (angleExp w) :=
  cauchyTransform_outside b _ (by rw [angleExp_norm,Real.one_lt_exp_iff]; exact neg_pos.mpr hw)

end Ransford.Manuscript
#print axioms Ransford.Manuscript.cauchyTransform_kernel
#print axioms Ransford.Manuscript.cauchyTransform_local_eq
#print axioms Ransford.Manuscript.cauchyTransform_hol
#print axioms Ransford.Manuscript.lemma_2_1

#print axioms Ransford.Manuscript.cauchy_angle_hol
#print axioms Ransford.Manuscript.cauchy_angle_up
#print axioms Ransford.Manuscript.cauchy_angle_down
