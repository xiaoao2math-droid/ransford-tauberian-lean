import RansfordRieszLocal
import Mathlib.Topology.Algebra.Group.Quotient

open Set Filter Metric Complex Topology
open scoped Topology
namespace Ransford.Analytic
open Ransford.Shift Ransford.Support
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Local support elimination for the actual right-limit distribution,
conditional on a holomorphic continuation of the two half-plane
functions. The weak trace and Abel/Riesz analysis are fully discharged. -/
theorem eliminate_support_neighborhood
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (A : Set ℝ) (hA : IsClosed A)
    (hpartial : ∀ u ∈ A, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (x₀ h : ℝ) (hh : 0 < h) (hhπ : h < Real.pi) (hx₀A : x₀ ∈ A)
    (hlocal : ∀ x ∈ Ioo (x₀-2*h) (x₀+2*h), (x : Angle) ∈ support b ↔ x ∈ A)
    (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G {z : ℂ | z.im ≠ 0 ∨ (z.re : Angle) ∉ support b})
    (hup : ∀ z, 0 < z.im → G z = rightF b (angleExp z))
    (hdown : ∀ z, z.im < 0 → G z = -rightP b (angleExp z)) :
    (x₀ : Angle) ∉ support b := by
  let K : Set ℝ := (fun x : ℝ => (x : Angle)) ⁻¹' support b
  have hK : IsClosed K := (support_closed b).preimage (AddCircle.continuous_mk' (2*Real.pi))
  have hoff := right_off_axis_bound a b C M ha hb ns hlim A hA ⟨x₀,hx₀A⟩ hpartial hM G hup hdown
  let U : Set Angle := (fun x : ℝ => (x : Angle)) '' Ioo (x₀-h) (x₀+h)
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hx₀U : (x₀ : Angle) ∈ U := ⟨x₀, ⟨by linarith,by linarith⟩,rfl⟩
  apply (support_local_iff b (x₀ : Angle)).2
  refine ⟨U, hU, hx₀U, ?_⟩
  intro φ hφ
  let s := x₀-Real.pi
  have htest (x : ℝ) (hx : x ∈ Ioc s (s+2*Real.pi)) (hφx : φ (x : Angle) ≠ 0) :
      x ∈ Ioo (x₀-h) (x₀+h) := by
    obtain ⟨y,hy,hxy⟩ := hφ (subset_tsupport φ hφx)
    have hyI : y ∈ Ioc s (s+2*Real.pi) := by
      dsimp [s]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2*Real.pi) hyI hx).mp hxy
    exact he ▸ hy
  have hGt : DifferentiableOn ℂ G {z : ℂ | z.im ≠ 0 ∨ z.re ∉ K} := hG
  have hGopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re ∉ K} :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl.union
      (hK.isOpen_compl.preimage Complex.continuous_re)
  have hr (x y : ℝ) (hx : x ∈ Ioo (x₀-h) (x₀+h)) (hy : y ≠ 0) :
      ‖G ((x : ℂ)+Complex.I*(y : ℂ))‖ ≤ 16*M :=
    local_riesz_bound_real K A hA ⟨x₀,hx₀A⟩ x₀ h M hh hM hx₀A hlocal G hGt hoff x y hx hy
  apply local_support_pair_zero a b C M (32*M) hM (by positivity) ha hb ns hns hlim A hA ⟨x₀,hx₀A⟩ hpartial φ s
  · intro t ht x hx hφx
    have hxJ := htest x hx hφx
    have hu : 0 < (((x : ℂ)+Complex.I*(t : ℂ))).im := by simpa [Complex.add_im,Complex.mul_im] using ht
    have hl : (((x : ℂ)+Complex.I*((-t : ℝ) : ℂ))).im < 0 := by
      simpa [Complex.add_im,Complex.mul_im] using ht
    have hF := hup _ hu
    have hP := hdown _ hl
    rw [angleExp_radial] at hF hP
    have hP' : rightP b (radial (-t) x) = -G ((x : ℂ)+Complex.I*((-t : ℝ) : ℂ)) := by rw [hP, neg_neg]
    rw [← hF, hP', ← sub_eq_add_neg]
    exact (norm_sub_le _ _).trans (by linarith [hr x t hxJ ht.ne', hr x (-t) hxJ (neg_ne_zero.mpr ht.ne')])
  · intro x hx hxa hφx
    have hxJ := htest x hx hφx
    have hxI : x ∈ Ioo (x₀-2*h) (x₀+2*h) := ⟨by linarith [hxJ.1], by linarith [hxJ.2]⟩
    have hxK : x ∉ K := fun hk => hxa ((hlocal x hxI).mp hk)
    have hxc : (x : ℂ) ∈ {z : ℂ | z.im ≠ 0 ∨ z.re ∉ K} := Or.inr (by simpa using hxK)
    have hc := (hGt.continuousOn.continuousAt (hGopen.mem_nhds hxc)).tendsto
    have hplus : Tendsto (fun t : ℝ => (x : ℂ)+Complex.I*(t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hc' : Continuous (fun t : ℝ => (x : ℂ)+Complex.I*(t : ℂ)) := by fun_prop
      simpa using hc'.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hminus : Tendsto (fun t : ℝ => (x : ℂ)+Complex.I*((-t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hc' : Continuous (fun t : ℝ => (x : ℂ)+Complex.I*((-t : ℝ) : ℂ)) := by fun_prop
      simpa using hc'.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have ht := (hc.comp hplus).sub (hc.comp hminus)
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hu : 0 < (((x : ℂ)+Complex.I*(t : ℂ))).im := by simpa [Complex.add_im,Complex.mul_im] using ht
    have hl : (((x : ℂ)+Complex.I*((-t : ℝ) : ℂ))).im < 0 := by
      simpa [Complex.add_im,Complex.mul_im] using ht
    simp only [Function.comp_apply, hup _ hu, hdown _ hl, angleExp_radial, sub_neg_eq_add]

/-- With the claimed Cauchy gluing supplied, the actual Baire argument
excludes every nonzero right limit. The pointwise bound is required only
on its distributional support. -/
theorem no_nonzero_right_limit_of_gluing
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (hpartial : ∀ x : ℝ, (x : Angle) ∈ support b →
      ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M)
    (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G {z : ℂ | z.im ≠ 0 ∨ (z.re : Angle) ∉ support b})
    (hup : ∀ z, 0 < z.im → G z = rightF b (angleExp z))
    (hdown : ∀ z, z.im < 0 → G z = -rightP b (angleExp z)) :
    ∀ k, b k = 0 := by
  intro k
  by_contra hk
  obtain ⟨x,hx⟩ := support_nonempty b C hb k hk
  let K : Set ℝ := (fun x : ℝ => (x : Angle)) ⁻¹' support b
  have hK : IsClosed K := (support_closed b).preimage (AddCircle.continuous_mk' (2*Real.pi))
  obtain ⟨y,hy⟩ := (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2*Real.pi))) x
  change (y : Angle) = x at hy
  have hKy : y ∈ K := by change (y : Angle) ∈ support b; rwa [hy]
  let _ : Nonempty K := ⟨⟨y,hKy⟩⟩
  let _ : CompleteSpace K := hK.isComplete.completeSpace_coe
  let f := fun n (x : K) => Ransford.partialSum a n (Complex.exp (Complex.I*((x : ℝ) : ℂ)))
  have hfc (n : ℕ) : Continuous (f n) := by
    unfold f Ransford.partialSum
    have hc : Continuous (fun x : K => ((x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp continuous_subtypeVal
    fun_prop
  obtain ⟨m, x₀, hx₀⟩ := Ransford.baire_pointwise_bound f hfc (fun x => hpartial x x.2)
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let h := min (r/4) (Real.pi/2)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hπ : h < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hrh : 2*h < r := by
    have hh' : h ≤ r/4 := min_le_left _ _
    linarith
  let A : Set ℝ := K ∩ Icc ((x₀ : ℝ)-2*h) ((x₀ : ℝ)+2*h)
  have hA : IsClosed A := hK.inter isClosed_Icc
  have hxA : (x₀ : ℝ) ∈ A := ⟨x₀.2,⟨by linarith,by linarith⟩⟩
  have hA_bound (u : ℝ) (hu : u ∈ A) (n : ℕ) :
      ‖Ransford.partialSum a n (Complex.exp (Complex.I*(u : ℂ)))‖ ≤ (m : ℝ) := by
    have huK : u ∈ K := hu.1
    let u' : K := ⟨u,huK⟩
    have huBall : u' ∈ ball x₀ r := by
      rw [mem_ball]
      change dist u (x₀ : ℝ) < r
      rw [Real.dist_eq]
      have hbound : |u-(x₀ : ℝ)| ≤ 2*h := abs_le.mpr ⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩
      exact hbound.trans_lt hrh
    exact (interior_subset (hsub huBall)) n
  have hlocal (u : ℝ) (hu : u ∈ Ioo ((x₀ : ℝ)-2*h) ((x₀ : ℝ)+2*h)) :
      (u : Angle) ∈ support b ↔ u ∈ A :=
    ⟨fun huK => ⟨huK,⟨hu.1.le,hu.2.le⟩⟩, fun h => h.1⟩
  have hcontr := eliminate_support_neighborhood a b C m (by positivity)
    ha hb ns hns hlim A hA hA_bound (x₀ : ℝ) h hh hπ hxA hlocal G hG hup hdown
  exact hcontr x₀.2

/-- Conditional final coefficient theorem: only the analytic continuation
of each right-limit Cauchy transform off its actual distributional support
is left as an explicit hypothesis. No weak trace, Riesz bound, distribution
nonemptiness, regular arc argument or Baire step is assumed. -/
theorem coefficient_decay_of_rightLimit_gluing (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C)
    (hregular : ∀ x : ℝ,
      (¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M) →
      ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ (x : Angle) ∈ W ∧ ContinuousOn H W ∧
        (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (hglue : ∀ (b : ℤ → ℂ) (ns : ℕ → ℕ),
      StrictMono ns → (∀ k, ‖b k‖ ≤ C) →
      (∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) →
      ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z : ℂ | z.im ≠ 0 ∨ (z.re : Angle) ∉ support b} ∧
      (∀ z, 0 < z.im → G z = rightF b (angleExp z)) ∧
      (∀ z, z.im < 0 → G z = -rightP b (angleExp z))) :
    Tendsto a atTop (𝓝 0) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε,hε,hfreq⟩ := hn
  have hfreq' : ∃ᶠ n : ℕ in atTop, ε ≤ ‖extendCoeffs a (n : ℤ)‖ := by
    apply hfreq.mono
    intro n hn'
    simpa [extendCoeffs, dist_zero_right] using hn'
  obtain ⟨b,hb,_,hb₀,ns,hns,hlim⟩ :=
    Ransford.nonzero_right_limit (extendCoeffs a) C ε (extend_bound a C ha) hε hfreq'
  have hnt : Tendsto ns atTop atTop := hns.tendsto_atTop
  obtain ⟨G,hG,hup,hdown⟩ := hglue b ns hns hb hlim
  have hpartial (x : ℝ) (hx : (x : Angle) ∈ support b) :
      ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*(x : ℂ)))‖ ≤ M := by
    by_contra hh
    obtain ⟨W,H,hW,hxW,hH,hagree⟩ := hregular x hh
    have hd := right_support_not_regular a b C ha ns hnt hlim W hW H hH hagree
    exact Set.disjoint_left.mp hd hxW hx
  have hzero := no_nonzero_right_limit_of_gluing a b C ha hb ns hnt hlim hpartial G hG hup hdown 0
  exact hb₀ hzero

end Ransford.Analytic

#print axioms Ransford.Analytic.eliminate_support_neighborhood

#print axioms Ransford.Analytic.no_nonzero_right_limit_of_gluing

#print axioms Ransford.Analytic.coefficient_decay_of_rightLimit_gluing
