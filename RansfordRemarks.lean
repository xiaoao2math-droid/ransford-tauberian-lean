import RansfordGluing

open Set Filter Metric Complex Topology
open scoped Topology
noncomputable section
namespace Ransford.Analytic
open Ransford.Support Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Remark on the necessity of including every singular point:
the geometric Taylor coefficients are all one, but the partial sums
are bounded at every other point of the unit circle. -/
theorem geometric_counterexample :
    (∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∀ n,
        ‖Ransford.partialSum (fun _ => 1) n z‖ ≤ 2/‖1-z‖) ∧
      ¬ Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
  constructor
  · intro z hn hz n
    have hd : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
    have he : (1-z) * Ransford.partialSum (fun _ => 1) n z = 1-z^n := by
      unfold Ransford.partialSum
      simp only [one_mul]
      rw [mul_comm,show 1-z = -(z-1) by ring, mul_neg,geom_sum_mul]
      ring
    rw [le_div_iff₀ hd, mul_comm, ← norm_mul, he]
    exact (norm_sub_le _ _).trans (by rw [norm_one,norm_pow,hn,one_pow]; norm_num)
  · intro ht
    have ht' : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique ht' ht)

/-- Interior of each common-bound set is empty in the lifted support,
with the analytic gluing now discharged by the verified construction. -/
theorem bounded_level_interior_empty
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (m : ℕ) :
    interior {x : {x : ℝ // (x : Angle) ∈ support b} |
      ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*((x : ℝ) : ℂ)))‖ ≤ (m : ℝ)} = ∅ := by
  let K := (fun x : ℝ => (x : Angle)) ⁻¹' support b
  have hK : IsClosed K := (support_closed b).preimage (AddCircle.continuous_mk' (2*Real.pi))
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x₀ hx₀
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
    have huK := hu.1
    let u' : {x : ℝ // (x : Angle) ∈ support b} := ⟨u,huK⟩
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
    ha hb ns hns hlim A hA hA_bound (x₀ : ℝ) h hh hπ hxA hlocal
    (glued b) (glued_holomorphic b C hb) (glued_up b) (glued_down b)
  exact hcontr x₀.2

/-- The residual unboundedness assertion of the last remark, on the
real lift of the support (the periodic angle-coordinate form). -/
theorem residual_unboundedness
    (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    Dense {x : {x : ℝ // (x : Angle) ∈ support b} |
      ¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*((x : ℝ) : ℂ)))‖ ≤ M} ∧
    IsGδ {x : {x : ℝ // (x : Angle) ∈ support b} |
      ¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (Complex.exp (Complex.I*((x : ℝ) : ℂ)))‖ ≤ M} := by
  let K := (fun x : ℝ => (x : Angle)) ⁻¹' support b
  have hK : IsClosed K := (support_closed b).preimage (AddCircle.continuous_mk' (2*Real.pi))
  let _ : CompleteSpace K := hK.isComplete.completeSpace_coe
  let f := fun n (x : K) => Ransford.partialSum a n (Complex.exp (Complex.I*((x : ℝ) : ℂ)))
  let U := fun m : ℕ => {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ
  have hfc (n : ℕ) : Continuous (f n) := by
    unfold f Ransford.partialSum
    have hc : Continuous (fun x : K => ((x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp continuous_subtypeVal
    fun_prop
  have hopen (m : ℕ) : IsOpen (U m) := by
    change IsOpen ({x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ)
    rw [isOpen_compl_iff]
    rw [show {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)} = ⋂ n : ℕ, {x : K | ‖f n x‖ ≤ (m : ℝ)} by ext x; simp]
    exact isClosed_iInter fun n => isClosed_le (hfc n).norm continuous_const
  have hdense (m : ℕ) : Dense (U m) := by
    rw [show U m = {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ by rfl, ← interior_eq_empty_iff_dense_compl]
    exact bounded_level_interior_empty a b C ha hb ns hns hlim m
  have he : {x : K | ¬ ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M} = ⋂ m, U m := by
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro m hm
      exact hx ⟨m,hm⟩
    · intro hx hb
      obtain ⟨M,hM⟩ := hb
      obtain ⟨m,hm⟩ := exists_nat_ge M
      exact (mem_iInter.mp hx m) (fun n => (hM n).trans hm)
  change Dense {x : K | ¬ ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M} ∧ IsGδ {x : K | ¬ ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M}
  rw [he]
  exact ⟨dense_iInter_of_isOpen_nat hopen hdense, IsGδ.iInter_of_isOpen hopen⟩

end Ransford.Analytic

#print axioms Ransford.Analytic.geometric_counterexample
#print axioms Ransford.Analytic.bounded_level_interior_empty
#print axioms Ransford.Analytic.residual_unboundedness
