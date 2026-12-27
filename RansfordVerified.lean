import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Ransford Problem 5.72: initial checked components

These theorems are individual components of the manuscript, not a formalization
of the full main theorem. The distributional support and weak trace arguments
are not assumed as axioms here.
-/

open Set Filter Topology BigOperators
open scoped ComplexConjugate
noncomputable section
namespace Ransford

def partialSum (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, a k * z ^ k


/-- Extraction of two-sided right limits by sequential compactness of the
countable product of closed disks. If infinitely many original terms are
away from zero, the extracted right limit has nonzero zeroth coefficient. -/
theorem nonzero_right_limit (a : ℤ → ℂ) (C ε : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hε : 0 < ε)
    (hf : ∃ᶠ n : ℕ in atTop, ε ≤ ‖a (n : ℤ)‖) :
    ∃ b : ℤ → ℂ, (∀ k, ‖b k‖ ≤ C) ∧ ε ≤ ‖b 0‖ ∧ b 0 ≠ 0 ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ k : ℤ, Tendsto (fun j => a ((ns j : ℤ) + k)) atTop (𝓝 (b k)) := by
  let K : Set (ℤ → ℂ) := {b | ∀ k, b k ∈ Metric.closedBall 0 C}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  let L : Set (ℤ → ℂ) := {b | ε ≤ ‖b 0‖}
  have hL : IsClosed L := isClosed_le continuous_const (continuous_apply 0).norm
  have hs : IsCompact (K ∩ L) := hK.inter_right hL
  let u : ℕ → ℤ → ℂ := fun n k => a ((n : ℤ) + k)
  have hfreq : ∃ᶠ n in atTop, u n ∈ K ∩ L := by
    apply hf.mono
    intro n hn
    exact ⟨fun k => mem_closedBall_zero_iff.mpr (ha _), by simpa [L, u] using hn⟩
  obtain ⟨b, hb, ns, hns, htend⟩ := hs.tendsto_subseq' hfreq
  exact ⟨b, fun k => mem_closedBall_zero_iff.mp (hb.1 k), hb.2, norm_pos_iff.mp (hε.trans_le hb.2), ns, hns,
    fun k => tendsto_pi_nhds.mp htend k⟩

/-- A bound at just one point of the unit circle bounds all coefficients.
The index in partialSum is exclusive. -/
theorem coefficient_bound (a : ℕ → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (M : ℝ) (h : ∀ n, ‖partialSum a n ζ‖ ≤ M) (n : ℕ) :
    ‖a n‖ ≤ 2 * M := by
  have hs : partialSum a (n + 1) ζ - partialSum a n ζ = a n * ζ ^ n := by
    simp only [partialSum, Finset.sum_range_succ]
    abel
  calc
    ‖a n‖ = ‖a n * ζ ^ n‖ := by simp [norm_pow, hζ]
    _ = ‖partialSum a (n + 1) ζ - partialSum a n ζ‖ := by rw [hs]
    _ ≤ ‖partialSum a (n + 1) ζ‖ + ‖partialSum a n ζ‖ := norm_sub_le _ _
    _ ≤ 2 * M := by linarith [h n, h (n + 1)]


/-- Forward shifted sums at a unit-circle point are bounded by twice the
bound on the original partial sums, as in Lemma 2.2. -/
theorem forward_shift_bound (a : ℕ → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (M : ℝ) (h : ∀ n, ‖partialSum a n ζ‖ ≤ M) (n l : ℕ) :
    ‖∑ k ∈ Finset.range (l + 1), a (n + k) * ζ ^ k‖ ≤ 2 * M := by
  let T := ∑ k ∈ Finset.range (l + 1), a (n + k) * ζ ^ k
  have hshift : ζ ^ n * T = partialSum a (n + (l + 1)) ζ - partialSum a n ζ := by
    dsimp [T, partialSum]
    rw [Finset.mul_sum, Finset.sum_range_add (fun k => a k * ζ ^ k) n (l + 1)]
    rw [add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_add]
    ring
  calc
    ‖T‖ = ‖ζ ^ n * T‖ := by simp [norm_pow, hζ]
    _ = ‖partialSum a (n + (l + 1)) ζ - partialSum a n ζ‖ := by rw [hshift]
    _ ≤ ‖partialSum a (n + (l + 1)) ζ‖ + ‖partialSum a n ζ‖ := norm_sub_le _ _
    _ ≤ 2 * M := by linarith [h n, h (n + (l + 1))]

/-- Pointwise bounded continuous functions admit a common bound on a
nonempty open subset of a nonempty Baire space. This formalizes the category
argument in the proof of Theorem 1.1 when the space is the right-limit support. -/
theorem baire_pointwise_bound {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] (f : ℕ → X → ℂ) (hc : ∀ n, Continuous (f n))
    (hb : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M) :
    ∃ m : ℕ, (interior {x : X | ∀ n, ‖f n x‖ ≤ (m : ℝ)}).Nonempty := by
  let K : ℕ → Set X := fun m => {x | ∀ n, ‖f n x‖ ≤ (m : ℝ)}
  have hclosed : ∀ m, IsClosed (K m) := by
    intro m
    have heq : K m = ⋂ n : ℕ, {x | ‖f n x‖ ≤ (m : ℝ)} := by
      ext x
      simp [K]
    rw [heq]
    exact isClosed_iInter fun n => isClosed_le (hc n).norm continuous_const
  have hcover : ⋃ m, K m = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨M, hM⟩ := hb x
    obtain ⟨m, hm⟩ := exists_nat_ge M
    exact ⟨m, fun n => (hM n).trans hm⟩
  exact nonempty_interior_of_iUnion_of_closed hclosed hcover

/-- The last contradiction of Theorem 1.1, conditional only on the
local-support-elimination property, stated as an explicit hypothesis. -/
theorem baire_contradiction {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] (f : ℕ → X → ℂ) (hc : ∀ n, Continuous (f n))
    (hb : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M)
    (helim : ∀ m : ℕ, interior {x : X | ∀ n, ‖f n x‖ ≤ (m : ℝ)} = ∅) :
    False := by
  obtain ⟨m, hm⟩ := baire_pointwise_bound f hc hb
  rw [helim m] at hm
  exact hm.ne_empty rfl

/-- The geometric majorant used after Abel summation in Lemma 2.2. -/
theorem abel_geometric_bound (B : ℕ → ℂ) (q : ℂ) (C : ℝ)
    (hq : ‖q‖ < 1) (hB : ∀ n, ‖B n‖ ≤ C) :
    ‖(1 - q) * ∑' n : ℕ, B n * q ^ n‖ ≤ ‖1 - q‖ * (C / (1 - ‖q‖)) := by
  have hs : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hterm : ∀ n : ℕ, ‖B n * q ^ n‖ ≤ C * ‖q‖ ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
  have hnorm : Summable (fun n : ℕ => ‖B n * q ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  have hsum : (∑' n : ℕ, ‖B n * q ^ n‖) ≤ C / (1 - ‖q‖) := by
    calc
      _ ≤ ∑' n : ℕ, C * ‖q‖ ^ n := hnorm.tsum_le_tsum hterm hs
      _ = C / (1 - ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hnorm).trans hsum) (norm_nonneg _)


/-- The power-series form of Abel summation for bounded partial sums.
B n is the inclusive partial sum of the coefficients c. -/
theorem abel_identity (c B : ℕ → ℂ) (q : ℂ) (C : ℝ)
    (hq : ‖q‖ < 1) (hB : ∀ n, ‖B n‖ ≤ C)
    (h0 : c 0 = B 0) (hstep : ∀ n, c (n + 1) = B (n + 1) - B n) :
    (∑' n : ℕ, c n * q ^ n) = (1 - q) * ∑' n : ℕ, B n * q ^ n := by
  let W : ℕ → ℂ := fun n => B n * q ^ n
  have hW : Summable W := by
    apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_norm_bounded
    intro n
    dsimp [W]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
  have hW1 : Summable (fun n : ℕ => W (n + 1)) := (summable_nat_add_iff 1).2 hW
  have hqW : Summable (fun n : ℕ => q * W n) := hW.mul_left q
  have hstep' : ∀ n : ℕ,
      c (n + 1) * q ^ (n + 1) = W (n + 1) - q * W n := by
    intro n
    rw [hstep n]
    simp only [W, pow_succ]
    ring
  have hc1 : Summable (fun n : ℕ => c (n + 1) * q ^ (n + 1)) := by
    simp_rw [hstep']
    exact hW1.sub hqW
  have hc : Summable (fun n : ℕ => c n * q ^ n) :=
    (summable_nat_add_iff 1).mp hc1
  calc
    (∑' n : ℕ, c n * q ^ n) =
        c 0 + ∑' n : ℕ, c (n + 1) * q ^ (n + 1) := by
      rw [hc.tsum_eq_zero_add]
      simp
    _ = W 0 + ∑' n : ℕ, (W (n + 1) - q * W n) := by
      simp_rw [hstep']
      simp [W, h0]
    _ = W 0 + ((∑' n : ℕ, W (n + 1)) - q * ∑' n : ℕ, W n) := by
      rw [hW1.tsum_sub hqW, tsum_mul_left]
    _ = (1 - q) * ∑' n : ℕ, B n * q ^ n := by
      change W 0 + ((∑' n : ℕ, W (n + 1)) - q * ∑' n : ℕ, W n) =
        (1 - q) * ∑' n : ℕ, W n
      rw [← add_sub_assoc, ← hW.tsum_eq_zero_add]
      ring

/-- The resulting Abel bound for the coefficient power series. -/
theorem abel_series_bound (c B : ℕ → ℂ) (q : ℂ) (C : ℝ)
    (hq : ‖q‖ < 1) (hB : ∀ n, ‖B n‖ ≤ C)
    (h0 : c 0 = B 0) (hstep : ∀ n, c (n + 1) = B (n + 1) - B n) :
    ‖∑' n : ℕ, c n * q ^ n‖ ≤ ‖1 - q‖ * (C / (1 - ‖q‖)) := by
  rw [abel_identity c B q C hq hB h0 hstep]
  exact abel_geometric_bound B q C hq hB

/-- The elementary ratio estimate in Lemma 2.2. -/
theorem abel_ratio_bound (q : ℂ) (t d : ℝ) (ht : 0 < t)
    (hq : ‖q‖ = Real.exp (-t))
    (hd : ‖1 - q‖ ≤ 1 - Real.exp (-t) + Real.exp (-t) * d) :
    ‖1 - q‖ / (1 - ‖q‖) ≤ 1 + d / (Real.exp t - 1) := by
  have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hneg : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hpos : 0 < 1 - Real.exp (-t) := sub_pos.mpr hneg
  rw [hq]
  calc
    _ ≤ (1 - Real.exp (-t) + Real.exp (-t) * d) / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_right hd hpos.le
    _ = 1 + d / (Real.exp t - 1) := by
      rw [Real.exp_neg]
      field_simp



/-- The complex geometric ratio estimate without assuming an intermediate
triangle-inequality bound. This is precisely the q factor in Lemma 2.2. -/
theorem abel_exp_ratio (t δ : ℝ) (ht : 0 < t) :
    let q : ℂ := (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
    ‖1 - q‖ / (1 - ‖q‖) ≤ 1 + |δ| / (Real.exp t - 1) := by
  dsimp only
  let r := Real.exp (-t)
  let e := Complex.exp (Complex.I * (δ : ℂ))
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have he : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal δ
  have hq : ‖(r : ℂ) * e‖ = Real.exp (-t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hdiff : ‖(1 : ℂ) - e‖ ≤ |δ| := by
    rw [norm_sub_rev]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have htri : ‖(1 : ℂ) - (r : ℂ) * e‖ ≤ 1 - r + r * |δ| := by
    calc
      _ = ‖(1 - (r : ℂ)) + (r : ℂ) * (1 - e)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) - (r : ℂ)‖ + ‖(r : ℂ) * (1 - e)‖ := norm_add_le _ _
      _ = (1 - r) + r * ‖(1 : ℂ) - e‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        norm_cast
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff hr.le)
  exact abel_ratio_bound ((r : ℂ) * e) t |δ| ht hq htri


/-- Forward half of the Abel estimate (Lemma 2.2), at a point reached by
moving radially by exp(-t) and rotating by δ from a unit-circle point ζ. -/
theorem forward_abel_estimate (a : ℕ → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (M : ℝ) (h : ∀ n, ‖partialSum a n ζ‖ ≤ M) (n : ℕ)
    (t δ : ℝ) (ht : 0 < t) :
    let q : ℂ := (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
    ‖∑' k : ℕ, a (n + k) * (ζ * q) ^ k‖ ≤
      2 * M * (1 + |δ| / (Real.exp t - 1)) := by
  dsimp only
  let q : ℂ := (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
  have hq : ‖q‖ = Real.exp (-t) := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hq1 : ‖q‖ < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  let c : ℕ → ℂ := fun k => a (n + k) * ζ ^ k
  let B : ℕ → ℂ := fun l => ∑ k ∈ Finset.range (l + 1), c k
  have hB : ∀ l, ‖B l‖ ≤ 2 * M := forward_shift_bound a ζ hζ M h n
  have h0 : c 0 = B 0 := by simp [B]
  have hstep : ∀ l, c (l + 1) = B (l + 1) - B l := by
    intro l
    simp only [B, Finset.sum_range_succ]
    abel
  change ‖∑' k : ℕ, a (n + k) * (ζ * q) ^ k‖ ≤ _
  simp only [mul_pow, ← mul_assoc]
  change ‖∑' k : ℕ, c k * q ^ k‖ ≤ _
  calc
    _ ≤ ‖1 - q‖ * (2 * M / (1 - ‖q‖)) :=
      abel_series_bound c B q (2 * M) hq1 hB h0 hstep
    _ = (2 * M) * (‖1 - q‖ / (1 - ‖q‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abel_exp_ratio t δ ht) (by positivity)


/-- Backward shifted coefficients, written without negative exponents:
for 1 ≤ k ≤ n this is a(n-k) ζ^(-k) and elsewhere it is zero. -/
def backwardCoeff (a : ℕ → ℂ) (ζ : ℂ) (n k : ℕ) : ℂ :=
  if 0 < k ∧ k ≤ n then (ζ ^ n)⁻¹ * (a (n - k) * ζ ^ (n - k)) else 0

/-- Backward shifted sums and their uniform bound, the second half
of Lemma 2.2's partial-sum calculation. -/
theorem backward_abel_estimate (a : ℕ → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (M : ℝ) (h : ∀ n, ‖partialSum a n ζ‖ ≤ M) (n : ℕ)
    (t δ : ℝ) (ht : 0 < t) :
    let q : ℂ := (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
    ‖∑' k : ℕ, backwardCoeff a ζ n k * q ^ k‖ ≤
      2 * M * (1 + |δ| / (Real.exp t - 1)) := by
  dsimp only
  let q : ℂ := (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
  have hq : ‖q‖ = Real.exp (-t) := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hq1 : ‖q‖ < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  let c := backwardCoeff a ζ n
  let B : ℕ → ℂ := fun l => (ζ ^ n)⁻¹ *
        (partialSum a n ζ - partialSum a (n - min l n) ζ)
  have hB : ∀ l, ‖B l‖ ≤ 2 * M := by
    intro l
    dsimp [B]
    rw [norm_mul, norm_inv, norm_pow, hζ, one_pow, inv_one, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [h n, h (n - min l n)])
  have h0 : c 0 = B 0 := by simp [c, backwardCoeff, B]
  have hstep : ∀ l, c (l + 1) = B (l + 1) - B l := by
    intro l
    by_cases hl : l < n
    · have h1 : min l n = l := Nat.min_eq_left hl.le
      have h2 : min (l + 1) n = l + 1 := Nat.min_eq_left (by omega)
      have hn : n - l = (n - (l + 1)) + 1 := by omega
      have hs : partialSum a (n - l) ζ =
          partialSum a (n - (l + 1)) ζ + a (n - (l + 1)) * ζ ^ (n - (l + 1)) := by
        rw [hn]
        simp [partialSum, Finset.sum_range_succ]
      simp only [c, backwardCoeff, Nat.zero_lt_succ, Nat.succ_le_iff, hl, and_self,
        ite_true, B, h1, h2]
      rw [hs]
      ring
    · have h1 : min l n = n := Nat.min_eq_right (by omega)
      have h2 : min (l + 1) n = n := Nat.min_eq_right (by omega)
      simp [c, backwardCoeff, hl, B, h1, h2]
  change ‖∑' k : ℕ, c k * q ^ k‖ ≤ _
  calc
    _ ≤ ‖1 - q‖ * (2 * M / (1 - ‖q‖)) :=
      abel_series_bound c B q (2 * M) hq1 hB h0 hstep
    _ = (2 * M) * (‖1 - q‖ / (1 - ‖q‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abel_exp_ratio t δ ht) (by positivity)


/-- Rewrite the backward coefficient as the actual inverse-power expression. -/
theorem backwardCoeff_inverse (a : ℕ → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0) (n k : ℕ) :
    backwardCoeff a ζ n k =
      if 0 < k ∧ k ≤ n then a (n - k) * (ζ⁻¹) ^ k else 0 := by
  unfold backwardCoeff
  split
  · rename_i hk
    have hpow : ζ ^ n = ζ ^ (n - k) * ζ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]
    rw [hpow, inv_pow]
    field_simp
  · rfl

/-- Rotate and contract the forward evaluation point. -/
theorem circle_phase_forward (t x u : ℝ) :
    Complex.exp (Complex.I * (u : ℂ)) *
        ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((x - u : ℝ) : ℂ))) =
      (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The inverse phase of a backward Laurent sum. -/
theorem circle_phase_backward (t x u : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ)))⁻¹ *
        ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((u - x : ℝ) : ℂ))) =
      (Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  rw [← Complex.exp_neg, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Both parts of Lemma 2.2's estimate, expressed in radial-angle coordinates.
A is the lift of the specified closed set on the unit circle. F uses the
shifted positive powers; P uses the finite backward powers at the exterior
point and is indexed by the magnitude of the negative exponent. -/
theorem abel_two_sided (a : ℕ → ℂ) (A : Set ℝ) (hA : IsClosed A)
    (hne : A.Nonempty) (M : ℝ)
    (h : ∀ u ∈ A, ∀ n, ‖partialSum a n (Complex.exp (Complex.I * (u : ℂ)))‖ ≤ M)
    (n : ℕ) (x t : ℝ) (ht : 0 < t) :
    max
       ‖∑' k : ℕ, a (n + k) *
         ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ k‖
       ‖∑' k : ℕ, if 0 < k ∧ k ≤ n then a (n - k) *
         ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) ^ k else 0‖
       ≤ 2 * M * (1 + Metric.infDist x A / (Real.exp t - 1)) := by
  obtain ⟨u, hu, hd⟩ := hA.exists_infDist_eq_dist hne x
  have hd' : Metric.infDist x A = |x - u| := by simpa [Real.dist_eq] using hd
  let ζ := Complex.exp (Complex.I * (u : ℂ))
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_I_mul_ofReal u
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hfor := forward_abel_estimate a ζ hζ M (h u hu) n t (x-u) ht
  have hback := backward_abel_estimate a ζ hζ M (h u hu) n t (u-x) ht
  dsimp only at hfor hback
  dsimp [ζ] at hfor
  rw [circle_phase_forward t x u] at hfor
  rw [← hd'] at hfor
  have hback' : (∑' k : ℕ, backwardCoeff a ζ n k *
      ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((u - x : ℝ) : ℂ))) ^ k)
      = ∑' k : ℕ, if 0 < k ∧ k ≤ n then a (n - k) *
         ((Real.exp (-t) : ℂ) * Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) ^ k else 0 := by
    apply tsum_congr
    intro k
    rw [backwardCoeff_inverse a ζ hζne n k]
    split
    · rw [mul_assoc, ← mul_pow]
      dsimp [ζ]
      rw [circle_phase_backward t x u]
    · simp
  rw [hback', abs_sub_comm u x, ← hd'] at hback
  exact max_le hfor hback


/-- The numerical implication used to obtain the uniform 4M graph bounds
from the two-sided Abel bound in Lemma 2.2. -/
theorem abel_graph_bound (M d t R : ℝ) (hM : 0 ≤ M) (ht : 0 < t)
    (hd : d ≤ t) (hR : R ≤ 2 * M * (1 + d / (Real.exp t - 1))) :
    R ≤ 4 * M := by
  have hden : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hdt : d ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hdiv : d / (Real.exp t - 1) ≤ 1 := (div_le_one hden).2 hdt
  calc
    R ≤ 2 * M * (1 + d / (Real.exp t - 1)) := hR
    _ ≤ 2 * M * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * M := by ring

/-- Exact M. Riesz auxiliary-factor estimate on the unit circle,
the algebraic heart of the maximum-modulus step in Lemma 3.1. -/
theorem riesz_unit_factor (w : ℂ) (hw : ‖w‖ = 1) :
    ‖1 - w ^ 2‖ = 2 * |w.im| := by
  have hunit : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖1 - w ^ 2‖ ^ 2 =
        (1 - (w.re * w.re - w.im * w.im)) ^ 2 +
          (0 - (w.re * w.im + w.im * w.re)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    _ = (1 - (w.re ^ 2 + w.im ^ 2)) ^ 2 + 4 * w.im ^ 2 := by ring
    _ = (2 * |w.im|) ^ 2 := by rw [hunit, mul_pow, sq_abs]; ring

/-- Maximum-modulus propagation of the auxiliary bound, through a disc. -/
theorem riesz_propagate (H : ℂ → ℂ) (x : ℂ) (r M : ℝ)
    (hr : 0 < r) (hH : DifferentiableOn ℂ H (Metric.closedBall x r))
    (hb : ∀ z ∈ Metric.sphere x r, ‖H z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall x r, ‖H z‖ ≤ M := by
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball x r)
    Metric.isBounded_ball
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hH
  · rw [frontier_ball _ hr.ne']
    exact hb
  · rwa [closure_ball _ hr.ne']


/-- The normalized M. Riesz maximum-modulus step of Lemma 3.1:
an apparent inverse-distance singularity near the real axis on
a circle yields a uniform bound on the vertical diameter. -/
theorem riesz_local_bound (G : ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 1))
    (hb : ∀ w : ℂ, ‖w‖ = 1 → w.im ≠ 0 →
      ‖G w‖ ≤ 2 * M * (1 + 3 / |w.im|))
    (y : ℝ) (hy : |y| ≤ 1) :
    ‖G ((y : ℂ) * Complex.I)‖ ≤ 16 * M := by
  let H : ℂ → ℂ := fun w => (1 - w ^ 2) * G w
  have hH : DifferentiableOn ℂ H (Metric.closedBall 0 1) := by
    apply DifferentiableOn.mul _ hG
    fun_prop
  have hboundary : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖H w‖ ≤ 16 * M := by
    intro w hw
    have hu : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hi : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hu.le
    change ‖(1 - w ^ 2) * G w‖ ≤ 16 * M
    rw [norm_mul, riesz_unit_factor w hu]
    by_cases hz : w.im = 0
    · simp [hz, hM]
    · have ha : 0 < |w.im| := abs_pos.mpr hz
      calc
        _ ≤ (2 * |w.im|) * (2 * M * (1 + 3 / |w.im|)) :=
          mul_le_mul_of_nonneg_left (hb w hu hz) (by positivity)
        _ = 4 * M * (|w.im| + 3) := by field_simp; ring
        _ ≤ 16 * M := by nlinarith
  have hp : (y : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact hy
  have hbound := riesz_propagate H 0 1 (16 * M) (by norm_num) hH hboundary
    ((y : ℂ) * Complex.I) hp
  have hfactor : 1 - (((y : ℂ) * Complex.I) ^ 2) = ((1 + y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  change ‖(1 - (((y : ℂ) * Complex.I) ^ 2)) * G ((y : ℂ) * Complex.I)‖ ≤ _ at hbound
  rw [norm_mul, hfactor, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
  have hnorm : 0 ≤ ‖G ((y : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) hnorm]

end Ransford

#print axioms Ransford.coefficient_bound
#print axioms Ransford.baire_pointwise_bound
#print axioms Ransford.baire_contradiction
#print axioms Ransford.abel_geometric_bound
#print axioms Ransford.abel_ratio_bound
#print axioms Ransford.riesz_unit_factor
#print axioms Ransford.riesz_propagate
#print axioms Ransford.abel_identity
#print axioms Ransford.abel_series_bound
#print axioms Ransford.riesz_local_bound
#print axioms Ransford.forward_shift_bound
#print axioms Ransford.abel_exp_ratio
#print axioms Ransford.forward_abel_estimate
#print axioms Ransford.backward_abel_estimate
#print axioms Ransford.backwardCoeff_inverse
#print axioms Ransford.circle_phase_forward
#print axioms Ransford.circle_phase_backward
#print axioms Ransford.abel_two_sided
#print axioms Ransford.nonzero_right_limit
#print axioms Ransford.abel_graph_bound
