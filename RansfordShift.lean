import RansfordJump
import RansfordVerified

open Set Filter MeasureTheory Complex
open scoped Topology NNReal
namespace Ransford.Shift

noncomputable def F (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a (n+k) * z^k

noncomputable def P (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (z^n)⁻¹ * ∑ k ∈ Finset.range n, a k * z^k

theorem F_summable (a : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖a k‖ ≤ C)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k => a (n+k) * z^k) := by
  apply Summable.of_norm_bounded (g := fun k => C * ‖z‖^k)
  · exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C
  · intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC (n+k)) (by positivity)

/-- The exact shifted Taylor identity in the punctured unit disk. -/
theorem shift_identity (a : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖a k‖ ≤ C)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    F a n z + P a n z = (z^n)⁻¹ * F a 0 z := by
  have h := (F_summable a C hC 0 z hz).sum_add_tsum_nat_add n
  simp only [zero_add] at h
  have htail : (∑' k : ℕ, a (k+n) * z^(k+n)) = z^n * F a n z := by
    rw [F, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [pow_add, Nat.add_comm k n]
    ring
  rw [htail] at h
  unfold F P
  simp only [zero_add]
  rw [← h]
  change _ + _ = (z^n)⁻¹ * (∑ k ∈ Finset.range n, a k * z^k + z^n * (∑' k : ℕ, a (n+k) * z^k))
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz₀), one_mul, add_comm]

/-- The exterior Laurent polynomial agrees with the backward series
used in the Abel estimate. -/
theorem P_eq_backward (a : ℕ → ℂ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    P a n z = ∑' k : ℕ, if 0 < k ∧ k ≤ n then a (n-k) * z⁻¹^k else 0 := by
  have hzero (k : ℕ) (hk : k ∉ Finset.range (n+1)) :
    (if 0 < k ∧ k ≤ n then a (n-k) * z⁻¹^k else 0) = 0 := by
    have hkn : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [hkn]
  rw [tsum_eq_sum (s := Finset.range (n+1)) hzero]
  rw [Finset.sum_range_succ']
  simp only [lt_self_iff_false, false_and, ite_false, add_zero]
  unfold P
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hk1 : 0 < k+1 := by omega
  have hk2 : k+1 ≤ n := by omega
  rw [ite_eq_left ⟨hk1, hk2⟩]
  have hn : n-(k+1) = n-1-k := by omega
  rw [hn, inv_pow]
  have hsum : (k+1)+(n-1-k) = n := by omega
  have hpow : z^n = z^(k+1) * z^(n-1-k) := by rw [← pow_add, hsum]
  rw [hpow, mul_inv]
  field_simp [hz]

noncomputable def radial (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ) - (t : ℂ))

theorem radial_ne_zero (t x : ℝ) : radial t x ≠ 0 := Complex.exp_ne_zero _

theorem radial_norm (t x : ℝ) : ‖radial t x‖ = Real.exp (-t) := by
  rw [radial, Complex.norm_exp]
  simp [Complex.mul_re, Complex.sub_re]

/-- Negative powers at interior/exterior radial points separate into
a real exponential and a unit-modulus angular character. -/
theorem radial_inv_pow (t x : ℝ) (k : ℕ) :
    (radial t x)⁻¹^k =
      (Real.exp ((k : ℝ)*t) : ℂ) * Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I) := by
  rw [radial, ← Complex.exp_neg, ← Complex.exp_natCast_mul,
      Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem P_radial_finite (a : ℕ → ℂ) (n : ℕ) (t x : ℝ) :
    P a n (radial t x) =
    ∑ k ∈ Finset.range (n+1), if 0 < k ∧ k ≤ n then
      a (n-k) * ((Real.exp ((k : ℝ)*t) : ℂ) *
        Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I)) else 0 := by
  rw [P_eq_backward a n _ (radial_ne_zero _ _)]
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [radial_inv_pow]
  · intro k hk
    have hk' : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [hk']

noncomputable def P_error_bound (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), ‖a (n-k)‖ * |Real.exp (-(k : ℝ)*t) - Real.exp ((k : ℝ)*t)|

/-- Uniform-in-angle exterior minus interior Laurent-polynomial estimate. -/
theorem P_radial_error (a : ℕ → ℂ) (n : ℕ) (t x : ℝ) :
    ‖P a n (radial (-t) x) - P a n (radial t x)‖ ≤ P_error_bound a n t := by
  rw [P_radial_finite, P_radial_finite, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold P_error_bound
  apply Finset.sum_le_sum
  intro k hk
  by_cases hkn : 0 < k ∧ k ≤ n
  · simp only [ite_eq_left hkn, mul_neg, neg_mul]
    have h : a (n-k) * ((Real.exp (-(k : ℝ)*t) : ℂ) *
      Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I)) -
      a (n-k) * ((Real.exp ((k : ℝ)*t) : ℂ) *
      Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I)) =
      a (n-k) * (((Real.exp (-(k : ℝ)*t) - Real.exp ((k : ℝ)*t) : ℝ) : ℂ) *
      Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I)) := by
        push_cast
        ring
    simp only [neg_mul] at h
    rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hunit : ‖Complex.exp (-(k : ℂ)*(x : ℂ)*Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im, Complex.neg_re]
    simp only [neg_mul] at hunit
    rw [hunit, mul_one]
  · simp only [hkn, ite_false, sub_self, norm_zero]
    positivity

theorem P_error_bound_tendsto (a : ℕ → ℂ) (n : ℕ) :
    Tendsto (P_error_bound a n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (P_error_bound a n) := by
    unfold P_error_bound
    fun_prop
  have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [P_error_bound] using h

/-- The exact o(1) Laurent-polynomial error, independently of x. -/
theorem P_radial_uniform_error (a : ℕ → ℂ) (n : ℕ) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : ℝ,
      ‖P a n (radial (-t) x) - P a n (radial t x)‖ ≤ ε := by
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (P_error_bound_tendsto a n)) ε hε] with t ht x
  have hb := P_radial_error a n t x
  rw [Real.dist_eq, sub_zero] at ht
  exact hb.trans (le_abs_self _ |>.trans ht.le)

/-- The shifted identity with the exterior polynomial differs from the
unit-modulus angular phase times F0 by a uniformly vanishing error
where F0 is bounded. This is exactly the shift estimate for the jump. -/
theorem shifted_jump_uniform_error (a : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖a k‖ ≤ C)
    (n : ℕ) (S : Set ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hF₀ : ∀ t > 0, ∀ x ∈ S, ‖F a 0 (radial t x)‖ ≤ M) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ S,
      ‖F a n (radial t x) + P a n (radial (-t) x) -
        Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I) * F a 0 (radial t x)‖ ≤ ε := by
  let B := fun t : ℝ => |Real.exp ((n : ℝ)*t)-1| * M + P_error_bound a n t
  have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |Real.exp ((n : ℝ)*t)-1| * M) := by fun_prop
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [B] using ht.add (P_error_bound_tendsto a n)
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp hB) ε he, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht₀ x hx
  have hunit : ‖Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im, Complex.neg_re]
  have hz : ‖radial t x‖ < 1 := by
    rw [radial_norm, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht₀
  have hid := shift_identity a C hC n (radial t x) hz (radial_ne_zero t x)
  rw [← inv_pow, radial_inv_pow] at hid
  have hrewrite :
    F a n (radial t x) + P a n (radial (-t) x) -
      Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I) * F a 0 (radial t x) =
    (((Real.exp ((n : ℝ)*t)-1 : ℝ) : ℂ) *
      Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I)) * F a 0 (radial t x) +
      (P a n (radial (-t) x) - P a n (radial t x)) := by
    push_cast at hid ⊢
    linear_combination hid
  rw [hrewrite]
  apply (norm_add_le _ _).trans
  have hterm : ‖(((Real.exp ((n : ℝ)*t)-1 : ℝ) : ℂ) *
      Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I)) * F a 0 (radial t x)‖
      ≤ |Real.exp ((n : ℝ)*t)-1| * M := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hunit, mul_one]
    exact mul_le_mul_of_nonneg_left (hF₀ t ht₀ x hx) (abs_nonneg _)
  have hsum := add_le_add hterm (P_radial_error a n t x)
  rw [Real.dist_eq, sub_zero] at ht
  exact hsum.trans ((le_abs_self (B t)).trans ht.le)

/-- The boundary trace pairing version of the shifted jump identity.
Every convergence hypothesis refers to the actual radial series.
No pointwise boundary values of the Taylor series are assumed. -/
theorem shifted_trace_pair_identity (a : ℕ → ℂ) (C : ℝ) (hC : ∀ k, ‖a k‖ ≤ C)
    (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S)
    (M : ℝ) (hM : 0 ≤ M) (T V T₀ ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (hF₀ : ∀ t > 0, ∀ x ∈ S, ‖F a 0 (radial t x)‖ ≤ M)
    (hFn : ∀ t > 0, ∀ x ∈ S, ‖F a n (radial t x)‖ ≤ M)
    (hPn : ∀ t > 0, ∀ x ∈ S, ‖P a n (radial (-t) x)‖ ≤ M)
    (hF₀m : ∀ t > 0, Measurable (fun x => F a 0 (radial t x)))
    (hFnm : ∀ t > 0, Measurable (fun x => F a n (radial t x)))
    (hPnm : ∀ t > 0, Measurable (fun x => P a n (radial (-t) x)))
    (hT : ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, S.indicator φ x * F a n (radial t x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, S.indicator φ x * T x)))
    (hV : ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, S.indicator φ x * P a n (radial (-t) x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, S.indicator φ x * V x)))
    (hT₀ : ∀ φ : ℝ → ℂ, Integrable φ →
      Tendsto (fun t : ℝ => ∫ x, S.indicator φ x * F a 0 (radial t x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, S.indicator φ x * T₀ x))) :
    (∫ x, S.indicator ψ x * T x) + (∫ x, S.indicator ψ x * V x) =
      ∫ x : ℝ, S.indicator (fun y : ℝ => ψ y * Complex.exp (-(n : ℂ)*(y : ℂ)*Complex.I)) x * T₀ x := by
  let phase := fun x : ℝ => Complex.exp (-(n : ℂ)*(x : ℂ)*Complex.I)
  have hphase (x : ℝ) : ‖phase x‖ = 1 := by
    dsimp [phase]
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im, Complex.neg_re]
  have hphasem : Measurable phase := by unfold phase; fun_prop
  let φ := fun x => ψ x * phase x
  have hφ : Integrable φ := hψ.mul_bdd hphasem.aestronglyMeasurable
    (Eventually.of_forall (fun x => (hphase x).le))
  have hε := Ransford.Jump.uniform_error_pair_zero S hS
    (fun t x => F a n (radial t x) + P a n (radial (-t) x) - phase x * F a 0 (radial t x))
    ψ hψ (shifted_jump_uniform_error a C hC n S M hM hF₀)
  have hlim := ((hT ψ hψ).add (hV ψ hψ)).sub (hT₀ φ hφ)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∫ x, S.indicator ψ x * F a n (radial t x)) +
       (∫ x, S.indicator ψ x * P a n (radial (-t) x))) -
       (∫ x, S.indicator φ x * F a 0 (radial t x)) =
      ∫ x, S.indicator ψ x * (F a n (radial t x) + P a n (radial (-t) x) -
          phase x * F a 0 (radial t x)) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hInt (f q : ℝ → ℂ) (hf : Integrable f) (hq : Measurable q)
        (hb : ∀ x ∈ S, ‖q x‖ ≤ M) :
        Integrable (fun x => S.indicator f x * q x) := by
      apply Integrable.mono' (hf.norm.const_mul M)
        ((hf.indicator hS).aestronglyMeasurable.mul hq.aestronglyMeasurable)
      filter_upwards [] with x
      change ‖S.indicator f x * q x‖ ≤ M * ‖f x‖
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
      · simp [indicator_of_notMem hx, mul_nonneg hM (norm_nonneg _)]
    have hI₁ := hInt ψ _ hψ (hFnm t ht) (hFn t ht)
    have hI₂ := hInt ψ _ hψ (hPnm t ht) (hPn t ht)
    have hI₀ := hInt φ _ hφ (hF₀m t ht) (hF₀ t ht)
    have hIsum : Integrable (fun x => S.indicator ψ x * F a n (radial t x) +
        S.indicator ψ x * P a n (radial (-t) x)) := hI₁.add hI₂
    rw [← integral_add hI₁ hI₂, ← integral_sub hIsum hI₀]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · simp [φ, hx]
      ring
    · simp [φ, hx]
  have hzero := tendsto_nhds_unique (hlim.congr' heq) hε
  exact sub_eq_zero.mp hzero

end Ransford.Shift

#print axioms Ransford.Shift.F_summable
#print axioms Ransford.Shift.shift_identity
#print axioms Ransford.Shift.P_eq_backward

#print axioms Ransford.Shift.radial_ne_zero
#print axioms Ransford.Shift.radial_norm
#print axioms Ransford.Shift.radial_inv_pow
#print axioms Ransford.Shift.P_radial_finite
#print axioms Ransford.Shift.P_radial_error
#print axioms Ransford.Shift.P_error_bound_tendsto
#print axioms Ransford.Shift.P_radial_uniform_error

#print axioms Ransford.Shift.shifted_jump_uniform_error

#print axioms Ransford.Shift.shifted_trace_pair_identity
