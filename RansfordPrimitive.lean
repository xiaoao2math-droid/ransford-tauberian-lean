import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A global primitive on the half-planes
The right-limit Cauchy transforms in the paper are holomorphic throughout
the upper or lower half-plane before restriction to the graph domains.
We construct primitives on these half-planes by compatible normalized
primitives on nested disks.
-/

open Set Filter Metric Complex
open scoped Topology
namespace Ransford.Primitive

noncomputable def upperDisk (n : ℕ) : Set ℂ :=
  ball (((n : ℝ) + 1 : ℝ) * Complex.I) ((n : ℝ) + 1)

theorem upperDisk_mem_iff (n : ℕ) (z : ℂ) :
    z ∈ upperDisk n ↔ z.re ^ 2 + z.im ^ 2 < 2 * ((n : ℝ) + 1) * z.im := by
  unfold upperDisk
  rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by positivity)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, sub_self, pow_two]
  constructor <;> intro h <;> nlinarith

theorem upperDisk_subset (n : ℕ) : upperDisk n ⊆ {z : ℂ | 0 < z.im} := by
  intro z hz
  have h := (upperDisk_mem_iff n z).1 hz
  by_contra hn
  change ¬ 0 < z.im at hn
  have hn' : z.im ≤ 0 := le_of_not_gt hn
  have hnp : 0 ≤ (n : ℝ) + 1 := by positivity
  have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ((n : ℝ) + 1)) hn'
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem upperDisk_mono : Monotone upperDisk := by
  intro n m hnm z hz
  have him := upperDisk_subset n hz
  change 0 < z.im at him
  rw [upperDisk_mem_iff] at hz ⊢
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  exact hz.trans_le (by gcongr)

theorem I_mem_upperDisk (n : ℕ) : Complex.I ∈ upperDisk n := by
  rw [upperDisk_mem_iff]
  simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem upperDisk_exhausts (z : ℂ) (hz : 0 < z.im) : ∃ n, z ∈ upperDisk n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((z.re ^ 2 + z.im ^ 2) / (2 * z.im))
  refine ⟨n, (upperDisk_mem_iff n z).2 ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 2 * z.im)] at hn
  nlinarith

/-- The upper half-plane has global primitives, without relying on an
unproved general simply-connected primitive theorem. -/
theorem upper_primitive (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {z : ℂ | 0 < z.im}) :
    ∃ Q : ℂ → ℂ, Q Complex.I = 0 ∧
      ∀ z, 0 < z.im → HasDerivAt Q (H z) z := by
  classical
  have hdisk (n : ℕ) : ∃ Q : ℂ → ℂ, Q Complex.I = 0 ∧
      ∀ z ∈ upperDisk n, HasDerivAt Q (H z) z := by
    have h := (hH.mono (upperDisk_subset n)).isExactOn_ball
    exact h.with_val_at Complex.I 0
  choose Q hQ using hdisk
  have hagree (n m : ℕ) (hnm : n ≤ m) : EqOn (Q n) (Q m) (upperDisk n) := by
    have h1 : DifferentiableOn ℂ (Q n) (upperDisk n) :=
      fun z hz => (hQ n).2 z hz |>.differentiableAt.differentiableWithinAt
    have h2 : DifferentiableOn ℂ (Q m) (upperDisk n) :=
      fun z hz => (hQ m).2 z (upperDisk_mono hnm hz) |>.differentiableAt.differentiableWithinAt
    have ho : IsOpen (upperDisk n) := isOpen_ball
    have hc : IsPreconnected (upperDisk n) := (convex_ball _ _).isPreconnected
    apply ho.eqOn_of_deriv_eq hc h1 h2 ?_ (I_mem_upperDisk n)
    · rw [(hQ n).1, (hQ m).1]
    · intro z hz
      rw [((hQ n).2 z hz).deriv, ((hQ m).2 z (upperDisk_mono hnm hz)).deriv]
  let N : ℂ → ℕ := fun z => if hz : 0 < z.im then (upperDisk_exhausts z hz).choose else 0
  have hN (z : ℂ) (hz : 0 < z.im) : z ∈ upperDisk (N z) := by
    simpa only [N, dite_eq_left hz] using (upperDisk_exhausts z hz).choose_spec
  let R : ℂ → ℂ := fun z => Q (N z) z
  have hR (n : ℕ) : EqOn R (Q n) (upperDisk n) := by
    intro z hz
    have him : 0 < z.im := upperDisk_subset n hz
    have hzN := hN z him
    dsimp [R]
    rcases le_total (N z) n with hn | hn
    · exact hagree _ _ hn hzN
    · exact (hagree _ _ hn hz).symm
  refine ⟨R, (hR 0 (I_mem_upperDisk 0)).trans (hQ 0).1, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := upperDisk_exhausts z hz
  apply ((hQ n).2 z hn).congr_of_eventuallyEq
  exact (hR n).eventuallyEq_of_mem (isOpen_ball.mem_nhds hn)

/-- The same primitive construction for the lower half-plane by reflection. -/
theorem lower_primitive (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {z : ℂ | z.im < 0}) :
    ∃ Q : ℂ → ℂ, Q (-Complex.I) = 0 ∧
      ∀ z, z.im < 0 → HasDerivAt Q (H z) z := by
  have hG : DifferentiableOn ℂ (fun z => -H (-z)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hz' : -z ∈ {z : ℂ | z.im < 0} := by simpa using hz
    have hh := (hH (-z) hz').differentiableAt (by
      apply IsOpen.mem_nhds ?_ hz'
      exact isOpen_lt Complex.continuous_im continuous_const)
    exact ((hh.comp z ((hasDerivAt_neg' z).differentiableAt)).neg).differentiableWithinAt
  obtain ⟨Q, hQ₀, hQ⟩ := upper_primitive _ hG
  refine ⟨fun z => Q (-z), by simpa using hQ₀, ?_⟩
  intro z hz
  have hz' : 0 < (-z).im := by simpa using hz
  simpa [Function.comp_def] using (hQ (-z) hz').comp z (hasDerivAt_neg' z)

end Ransford.Primitive

#print axioms Ransford.Primitive.upperDisk_mem_iff
#print axioms Ransford.Primitive.upperDisk_subset
#print axioms Ransford.Primitive.upperDisk_mono
#print axioms Ransford.Primitive.I_mem_upperDisk
#print axioms Ransford.Primitive.upperDisk_exhausts
#print axioms Ransford.Primitive.upper_primitive
#print axioms Ransford.Primitive.lower_primitive
