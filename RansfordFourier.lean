import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Circle Fourier pairings: independently checked components of Lemma 2.1.

These results make the distributional Fourier pairing explicit on tests with
absolutely summable Fourier coefficients. They do not by themselves prove
the support-elimination argument or weak trace continuity.
-/
open Filter Topology Set
open scoped BigOperators
noncomputable section
namespace RansfordFourier

/-- Pair a bounded sequence with an absolutely summable test coefficient sequence. -/
def coeffPair (b q : ℤ → ℂ) : ℂ := ∑' k : ℤ, b k * q k

theorem coeffPair_summable (b q : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C) (hq : Summable (fun k => ‖q k‖)) :
    Summable (fun k => b k * q k) := by
  apply (hq.mul_left C).of_norm_bounded
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

theorem coeffPair_bound (b q : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C) (hq : Summable (fun k => ‖q k‖)) :
    ‖coeffPair b q‖ ≤ C * ∑' k : ℤ, ‖q k‖ := by
  have hs := hq.mul_left C
  have hterm : ∀ k, ‖b k * q k‖ ≤ C * ‖q k‖ := by
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  change ‖∑' k : ℤ, b k * q k‖ ≤ _
  calc
    _ ≤ ∑' k : ℤ, ‖b k * q k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℤ, C * ‖q k‖ := hn.tsum_le_tsum hterm hs
    _ = _ := tsum_mul_left

theorem coeffPair_add (b p q : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C)
    (hp : Summable (fun k => ‖p k‖)) (hq : Summable (fun k => ‖q k‖)) :
    coeffPair b (p + q) = coeffPair b p + coeffPair b q := by
  simp only [coeffPair, Pi.add_apply, mul_add]
  exact (coeffPair_summable b p C hb hp).tsum_add (coeffPair_summable b q C hb hq)

theorem coeffPair_smul (b q : ℤ → ℂ) (c : ℂ) :
    coeffPair b (c • q) = c * coeffPair b q := by
  simp only [coeffPair, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (b _) c]
  rw [tsum_mul_left]

/-- Distributional right-limit convergence on all tests whose Fourier
coefficients are absolutely summable, by dominated convergence of the series. -/
theorem coeffPair_tendsto {X : Type*} {l : Filter X}
    (b : X → ℤ → ℂ) (B q : ℤ → ℂ) (C : ℝ)
    (hb : ∀ x k, ‖b x k‖ ≤ C) (hlim : ∀ k, Tendsto (fun x => b x k) l (𝓝 (B k)))
    (hq : Summable (fun k => ‖q k‖)) :
    Tendsto (fun x => coeffPair (b x) q) l (𝓝 (coeffPair B q)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => C * ‖q k‖) (hq.mul_left C)
  · intro k
    exact (hlim k).mul_const (q k)
  · exact Eventually.of_forall fun x k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x k) (norm_nonneg _)

theorem coeffPair_right_limit (a B q : ℤ → ℂ) (ns : ℕ → ℕ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C)
    (hlim : ∀ k, Tendsto (fun j => a ((ns j : ℤ) + k)) atTop (𝓝 (B k)))
    (hq : Summable (fun k => ‖q k‖)) :
    Tendsto (fun j => coeffPair (fun k => a ((ns j : ℤ) + k)) q)
      atTop (𝓝 (coeffPair B q)) :=
  coeffPair_tendsto _ B q C (fun _ _k => ha _) hlim hq

section Circle

variable {T : ℝ} [Fact (0 < T)]

def circlePair (b : ℤ → ℂ) (φ : AddCircle T → ℂ) : ℂ :=
  coeffPair b (fun k => AddCircle.fourierCoeff φ (-k))

/-- The pairing with a Fourier monomial recovers the prescribed coefficient. -/
theorem circlePair_monomial (b : ℤ → ℂ) (j : ℤ) :
    circlePair b (AddCircle.fourier (-j) : AddCircle T → ℂ) = b j := by
  unfold circlePair coeffPair
  rw [AddCircle.fourierCoeff_fourier]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [hk]

theorem circlePair_nonzero (b : ℤ → ℂ) (j : ℤ) (hb : b j ≠ 0) :
    ∃ φ : AddCircle T → ℂ, circlePair b φ ≠ 0 := by
  refine ⟨AddCircle.fourier (-j), ?_⟩
  simpa [circlePair_monomial] using hb


omit [Fact (0 < T)] in
/-- Power of the character of index -1 equals the character of index -n. -/
theorem fourier_neg_nat (n : ℕ) (x : AddCircle T) :
    AddCircle.fourier (-(n : ℤ)) x = (AddCircle.fourier (-1) x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, AddCircle.fourier_add, ih, pow_succ]

/-- Fourier coefficients of the Cauchy kernel inside the disk. -/
def insideCoeff (z : ℂ) (k : ℤ) : ℂ :=
  if k ≤ 0 then z ^ k.natAbs else 0

theorem insideCoeff_summable (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k : ℤ => ‖insideCoeff z k‖) := by
  have hg : Summable (fun n : ℕ => ‖z‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  apply Summable.of_nat_of_neg
  · apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · simp [insideCoeff, hn]
    · simp [insideCoeff, hn]
  · simpa [insideCoeff, norm_pow] using hg

theorem insideKernel_fourier (z : ℂ) (hz : ‖z‖ < 1) :
    AddCircle.fourierCoeff (fun x : AddCircle T =>
      (1 - z * AddCircle.fourier (-1) x)⁻¹) = insideCoeff z := by
  have hs := insideCoeff_summable z hz
  have hident : ∀ x : AddCircle T,
      (1 - z * AddCircle.fourier (-1) x)⁻¹ =
        ∑' k : ℤ, AddCircle.fourier k x • insideCoeff z k := by
    intro x
    let w := z * AddCircle.fourier (-1) x
    have hw : ‖w‖ < 1 := by
      change ‖z * AddCircle.fourier (-1) x‖ < 1
      have hnorm : ‖AddCircle.fourier (-1) x‖ = 1 := Circle.norm_coe _
      rw [norm_mul, hnorm, mul_one]
      exact hz
    have hf : Summable (fun k : ℤ => AddCircle.fourier k x • insideCoeff z k) := by
      apply hs.of_norm_bounded
      intro k
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hpos : ∀ n : ℕ, AddCircle.fourier (n : ℤ) x • insideCoeff z n =
        if n = 0 then 1 else 0 := by
      intro n
      by_cases hn : n = 0
      · simp [insideCoeff, hn]
      · simp [insideCoeff, hn]
    have hneg : ∀ n : ℕ, AddCircle.fourier (-(n : ℤ)) x • insideCoeff z (-(n : ℤ)) =
        w ^ n := by
      intro n
      rw [fourier_neg_nat, smul_eq_mul]
      simp only [insideCoeff, neg_nonpos.mpr (Int.natCast_nonneg n), ite_true,
        Int.natAbs_neg, Int.natAbs_natCast, w, mul_pow]
      ring
    let F : ℤ → ℂ := fun k => AddCircle.fourier k x • insideCoeff z k
    change Summable F at hf
    have hnat : Summable (fun n : ℕ => F (n : ℤ)) :=
      hf.comp_injective Nat.cast_injective
    have hnegS : Summable (fun n : ℕ => F (-(n : ℤ))) :=
      hf.comp_injective (neg_injective.comp Nat.cast_injective)
    have hsplit : (∑' k : ℤ, F k) = (∑' k : ℕ, F k) +
        (∑' k : ℕ, F (-(k : ℤ))) - F 0 :=
      hnat.tsum_of_nat_of_neg hnegS
    change (1 - w)⁻¹ = ∑' k : ℤ, F k
    rw [hsplit, ← tsum_geometric_of_norm_lt_one hw]
    change (∑' k : ℕ, w ^ k) =
      (∑' k : ℕ, AddCircle.fourier (k : ℤ) x • insideCoeff z k) +
      (∑' k : ℕ, AddCircle.fourier (-(k : ℤ)) x • insideCoeff z (-(k : ℤ))) -
      (AddCircle.fourier 0 x • insideCoeff z 0)
    simp_rw [hpos, hneg]
    simp [insideCoeff]
  rw [funext hident]
  exact AddCircle.fourierCoeff_tsum_fourier_smul hs

/-- For |z|<1, pairing with the Cauchy kernel produces the analytic
positive-power series, as asserted in Lemma 2.1. -/
theorem insideCauchy_pair (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) :
    circlePair b (fun x : AddCircle T => (1 - z * AddCircle.fourier (-1) x)⁻¹) =
      ∑' k : ℕ, b k * z ^ k := by
  unfold circlePair coeffPair
  rw [insideKernel_fourier (T := T) z hz]
  have hf : Summable (fun k : ℤ => b k * insideCoeff z (-k)) := by
    apply coeffPair_summable b _ C hb
    exact (insideCoeff_summable z hz).comp_injective neg_injective
  let F : ℤ → ℂ := fun k => b k * insideCoeff z (-k)
  change Summable F at hf
  have hnat : Summable (fun k : ℕ => F (k : ℤ)) := hf.comp_injective Nat.cast_injective
  have hnegS : Summable (fun k : ℕ => F (-(k : ℤ))) := hf.comp_injective (neg_injective.comp Nat.cast_injective)
  have hsplit := hnat.tsum_of_nat_of_neg hnegS
  change (∑' k : ℤ, F k) = _
  rw [hsplit]
  dsimp only [F]
  have hpos : ∀ k : ℕ, b (k : ℤ) * insideCoeff z (-(k : ℤ)) = b k * z ^ k := by
    intro k
    simp [insideCoeff, neg_nonpos.mpr (Int.natCast_nonneg k)]
  have hneg : ∀ k : ℕ, b (-(k : ℤ)) * insideCoeff z (-(-(k : ℤ))) =
      if k = 0 then b 0 else 0 := by
    intro k
    by_cases hk : k = 0
    · simp [insideCoeff, hk]
    · simp [insideCoeff, hk]
  simp_rw [hpos, hneg]
  simp [insideCoeff]


omit [Fact (0 < T)] in
/-- Positive-index version of the character power identity. -/
theorem fourier_pos_nat (n : ℕ) (x : AddCircle T) :
    AddCircle.fourier (n : ℤ) x = (AddCircle.fourier 1 x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]

def outsideCoeff (z : ℂ) (k : ℤ) : ℂ :=
  if 0 < k then -(z⁻¹) ^ k.natAbs else 0

theorem outsideCoeff_summable (z : ℂ) (hz : 1 < ‖z‖) :
    Summable (fun k : ℤ => ‖outsideCoeff z k‖) := by
  have hq : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hg := summable_geometric_of_lt_one (norm_nonneg (z⁻¹)) hq
  apply Summable.of_nat_of_neg
  · apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · simp [outsideCoeff, hn]
    · simp [outsideCoeff, Nat.pos_of_ne_zero hn, norm_pow]
  · have hh : ∀ n : ℕ, outsideCoeff z (-(n : ℤ)) = 0 := by
      intro n
      rw [outsideCoeff, ite_eq_right (not_lt.mpr (neg_nonpos.mpr (Int.natCast_nonneg n)))]
    simp_rw [hh, norm_zero]
    exact summable_zero

theorem outsideKernel_fourier (z : ℂ) (hz : 1 < ‖z‖) :
    AddCircle.fourierCoeff (fun x : AddCircle T =>
      (1 - z * AddCircle.fourier (-1) x)⁻¹) = outsideCoeff z := by
  have hs := outsideCoeff_summable z hz
  have hident : ∀ x : AddCircle T,
      (1 - z * AddCircle.fourier (-1) x)⁻¹ =
        ∑' k : ℤ, AddCircle.fourier k x • outsideCoeff z k := by
    intro x
    let w := z⁻¹ * AddCircle.fourier 1 x
    have hw : ‖w‖ < 1 := by
      change ‖z⁻¹ * AddCircle.fourier 1 x‖ < 1
      have hnorm : ‖AddCircle.fourier 1 x‖ = 1 := Circle.norm_coe _
      rw [norm_mul, hnorm, mul_one, norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    have hzz : z ≠ 0 := by
      intro he
      norm_num [he] at hz
    have eMul : AddCircle.fourier (-1) x * AddCircle.fourier 1 x = 1 := by
      rw [← AddCircle.fourier_add]
      simp
    have hwMul : (z * AddCircle.fourier (-1) x) * w = 1 := by
      change z * AddCircle.fourier (-1) x * (z⁻¹ * AddCircle.fourier 1 x) = 1
      calc
        _ = (z * z⁻¹) * (AddCircle.fourier (-1) x * AddCircle.fourier 1 x) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hzz, eMul, one_mul]
    have hwne : w ≠ 0 := by
      intro he
      simp [he] at hwMul
    have h1w : 1 - w ≠ 0 := by
      intro he
      have hw1 : w = 1 := by linear_combination -he
      simp [hw1] at hw
    have hk : (1 - z * AddCircle.fourier (-1) x)⁻¹ = 1 - (1 - w)⁻¹ := by
      have hn : z * AddCircle.fourier (-1) x = w⁻¹ := by
        calc
          _ = (z * AddCircle.fourier (-1) x) * w * w⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hwne, mul_one]
          _ = w⁻¹ := by rw [hwMul, one_mul]
      rw [hn]
      have hw1 : w - 1 ≠ 0 := by intro he; apply h1w; linear_combination -he
      have hn1 : 1 - w⁻¹ ≠ 0 := by
        intro he
        field_simp [hwne] at he
        exact hw1 (by linear_combination he)
      field_simp [hwne, h1w, hw1, hn1]
      ring
    let F : ℤ → ℂ := fun k => AddCircle.fourier k x • outsideCoeff z k
    have hf : Summable F := by
      apply hs.of_norm_bounded
      intro k
      change ‖AddCircle.fourier k x • outsideCoeff z k‖ ≤ _
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hnat : Summable (fun n : ℕ => F (n : ℤ)) :=
      hf.comp_injective Nat.cast_injective
    have hneg : Summable (fun n : ℕ => F (-(n : ℤ))) :=
      hf.comp_injective (neg_injective.comp Nat.cast_injective)
    have hsplit : (∑' k : ℤ, F k) = (∑' k : ℕ, F k) +
        (∑' k : ℕ, F (-(k : ℤ))) - F 0 :=
      hnat.tsum_of_nat_of_neg hneg
    have hzero : F 0 = 0 := by simp [F, outsideCoeff]
    have hnegzero : ∀ n : ℕ, F (-(n : ℤ)) = 0 := by simp [F, outsideCoeff]
    have hpos : ∀ n : ℕ, F ((n + 1 : ℕ) : ℤ) = -(w ^ (n+1)) := by
      intro n
      change AddCircle.fourier ((n + 1 : ℕ) : ℤ) x •
        outsideCoeff z ((n + 1 : ℕ) : ℤ) = _
      rw [fourier_pos_nat, smul_eq_mul]
      simp only [outsideCoeff, Int.natCast_pos.mpr (Nat.zero_lt_succ n), ite_true,
        Int.natAbs_natCast, w, mul_pow]
      ring
    change _ = ∑' k : ℤ, F k
    rw [hsplit, hzero]
    simp_rw [hnegzero]
    rw [tsum_zero, add_zero, sub_zero, hnat.tsum_eq_zero_add]
    change _ = F 0 + _
    rw [hzero, zero_add]
    simp_rw [hpos]
    rw [tsum_neg]
    have hgeo := (summable_geometric_of_norm_lt_one hw).tsum_eq_zero_add
    have htail : (∑' n : ℕ, w ^ (n + 1)) = (1 - w)⁻¹ - 1 := by
      rw [tsum_geometric_of_norm_lt_one hw, pow_zero] at hgeo
      linear_combination -hgeo
    rw [htail, hk]
    ring
  rw [funext hident]
  exact AddCircle.fourierCoeff_tsum_fourier_smul hs

/-- Exterior Cauchy pairing, negative powers corresponding to the
negative-index part of the right limit. -/
theorem outsideCauchy_pair (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (z : ℂ) (hz : 1 < ‖z‖) :
    circlePair b (fun x : AddCircle T => (1 - z * AddCircle.fourier (-1) x)⁻¹) =
      -(∑' k : ℕ, b (-((k+1 : ℕ) : ℤ)) * (z⁻¹) ^ (k+1)) := by
  unfold circlePair coeffPair
  rw [outsideKernel_fourier (T := T) z hz]
  let F : ℤ → ℂ := fun k => b k * outsideCoeff z (-k)
  have hf : Summable F := coeffPair_summable b _ C hb
    ((outsideCoeff_summable z hz).comp_injective neg_injective)
  have hnat : Summable (fun k : ℕ => F (k : ℤ)) := hf.comp_injective Nat.cast_injective
  have hneg : Summable (fun k : ℕ => F (-(k : ℤ))) :=
    hf.comp_injective (neg_injective.comp Nat.cast_injective)
  change (∑' k : ℤ, F k) = _
  rw [hnat.tsum_of_nat_of_neg hneg]
  have hp : ∀ k : ℕ, F k = 0 := by simp [F, outsideCoeff]
  have h0 : F 0 = 0 := by simp [F, outsideCoeff]
  simp_rw [hp]
  rw [tsum_zero, zero_add, h0, sub_zero, hneg.tsum_eq_zero_add]
  change F 0 + _ = _
  rw [h0, zero_add]
  rw [← tsum_neg]
  apply tsum_congr
  intro k
  change b (-((k+1 : ℕ) : ℤ)) * outsideCoeff z (-(-((k+1 : ℕ) : ℤ))) = _
  rw [neg_neg, outsideCoeff, ite_eq_left (Int.natCast_pos.mpr (Nat.zero_lt_succ k)), Int.natAbs_natCast]
  ring


/-- Shift Fourier coefficients by multiplying a test with a character. -/
theorem fourierCoeff_character_mul (φ : AddCircle T → ℂ) (m n : ℤ) :
    AddCircle.fourierCoeff (fun x => AddCircle.fourier m x * φ x) n =
      AddCircle.fourierCoeff φ (n - m) := by
  unfold AddCircle.fourierCoeff
  congr 1
  funext x
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← AddCircle.fourier_add, neg_sub, add_comm (-n) m]
  ring_nf

/-- Modulating the distribution by a character shifts its Fourier sequence. -/
theorem circlePair_modulate (b : ℤ → ℂ) (φ : AddCircle T → ℂ) (n : ℤ) :
    circlePair (fun k => b (k + n)) φ =
      circlePair b (fun x => AddCircle.fourier (-n) x * φ x) := by
  unfold circlePair coeffPair
  simp_rw [fourierCoeff_character_mul]
  let F : ℤ → ℂ := fun k => b k * AddCircle.fourierCoeff φ (-k - -n)
  have h := (Equiv.addRight n).tsum_eq F
  convert h using 2
  simp [F]

/-- When the coefficient sequence is absolutely summable, the circle
pairing is exactly integration against the continuous Fourier series. -/
theorem circlePair_integral_series (c : ℤ → ℂ) (φ : AddCircle T → ℂ)
    (hc : Summable (fun k => ‖c k‖)) (hφ : Continuous φ) :
    circlePair c φ =
      ∫ x : AddCircle T, (∑' k : ℤ, c k * AddCircle.fourier k x) * φ x
        ∂AddCircle.haarAddCircle := by
  let F : ℤ → AddCircle T → ℂ := fun k x => c k * AddCircle.fourier k x * φ x
  have hF : ∀ k, MeasureTheory.Integrable (F k) AddCircle.haarAddCircle := by
    intro k
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [F]
      exact ((AddCircle.fourier k).continuous.const_mul _).mul hφ
    · exact HasCompactSupport.of_compactSpace _
  have hsum : Summable (fun k => ∫ x, ‖F k x‖ ∂AddCircle.haarAddCircle) := by
    have heq : ∀ k, (∫ x, ‖F k x‖ ∂AddCircle.haarAddCircle) =
        ‖c k‖ * ∫ x, ‖φ x‖ ∂AddCircle.haarAddCircle := by
      intro k
      have hh : ∀ x : AddCircle T, ‖F k x‖ = ‖c k‖ * ‖φ x‖ := by
        intro x
        have hnorm : ‖AddCircle.fourier k x‖ = 1 := Circle.norm_coe _
        change ‖c k * AddCircle.fourier k x * φ x‖ = _
        rw [norm_mul, norm_mul, hnorm, mul_one]
      simp_rw [hh, MeasureTheory.integral_const_mul]
    simp_rw [heq]
    apply hc.mul_right
  unfold circlePair coeffPair
  calc
    (∑' k : ℤ, c k * AddCircle.fourierCoeff φ (-k)) =
        ∑' k : ℤ, ∫ x, F k x ∂AddCircle.haarAddCircle := by
      apply tsum_congr
      intro k
      unfold AddCircle.fourierCoeff
      simp only [neg_neg, smul_eq_mul, F]
      simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
    _ = ∫ x, (∑' k : ℤ, F k x) ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_tsum_of_summable_integral_norm hF hsum
    _ = _ := by
      congr 1
      funext x
      dsimp [F]
      rw [tsum_mul_right]


/-- Riemann-Lebesgue decay on the circle for continuous functions; here it is
a consequence of Parseval, sufficient for smooth compactly supported tests
times an analytic function on a regular arc. -/
theorem circleCoeff_decay (φ : C(AddCircle T, ℂ)) :
    Tendsto (AddCircle.fourierCoeff (φ : AddCircle T → ℂ)) cofinite (𝓝 0) := by
  have hs : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff (φ : AddCircle T → ℂ) k‖ ^ 2) := by
    simpa only [AddCircle.fourierCoeff_toLp] using
      (AddCircle.hasSum_sq_fourierCoeff
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ φ)).summable
  have hsq := hs.tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using ht

/-- Right-limit pairings vanish on any local test whose original modulated
pairings agree with ordinary Fourier coefficients of a continuous product.
The explicit agreement hypothesis is the remaining local boundary regularity
step, not a theorem asserted without proof. -/
theorem rightLimit_local_vanish (a b : ℤ → ℂ) (ns : ℕ → ℕ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C)
    (hns : Tendsto (fun j => (ns j : ℤ)) atTop cofinite)
    (hlim : ∀ k, Tendsto (fun j => a ((ns j : ℤ) + k)) atTop (𝓝 (b k)))
    (φ : AddCircle T → ℂ)
    (hφ : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖))
    (g : C(AddCircle T, ℂ))
    (hloc : ∀ n : ℤ, circlePair a (fun x => AddCircle.fourier (-n) x * φ x) =
        AddCircle.fourierCoeff (g : AddCircle T → ℂ) n) :
    circlePair b φ = 0 := by
  have h₁ : Tendsto (fun j => circlePair (fun k => a (k + (ns j : ℤ))) φ) atTop (𝓝 (circlePair b φ)) := by
    apply coeffPair_tendsto _ _ _ C (fun _ k => ha _) _ hφ
    intro k
    simpa [add_comm] using hlim k
  have h₂ : Tendsto (fun j => AddCircle.fourierCoeff (g : AddCircle T → ℂ) (ns j : ℤ)) atTop (𝓝 0) :=
    (circleCoeff_decay g).comp hns
  have hEq : (fun j => circlePair (fun k => a (k + (ns j : ℤ))) φ) =
      (fun j => AddCircle.fourierCoeff (g : AddCircle T → ℂ) (ns j : ℤ)) := by
    funext j
    rw [circlePair_modulate, hloc]
  rw [hEq] at h₁
  exact tendsto_nhds_unique h₁ h₂

end Circle

/-- The Poisson radial damping multiplier: two-sided integer geometric series. -/
theorem poisson_weight_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun k : ℤ => Real.exp (-t * (k.natAbs : ℝ))) := by
  apply Summable.of_nat_of_neg
  · simpa [← Real.exp_natCast_mul, mul_comm] using
      summable_geometric_of_lt_one (Real.exp_pos (-t)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  · simpa [← Real.exp_natCast_mul, mul_comm] using
      summable_geometric_of_lt_one (Real.exp_pos (-t)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

/-- Poisson regularization converges to the limiting pairing, on any
test with absolutely summable Fourier coefficients. -/
theorem coeffPair_poisson_limit (b q : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C)
    (hq : Summable (fun k => ‖q k‖)) :
    Tendsto (fun t : ℝ => coeffPair (fun k => (Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k) q)
        (𝓝[>] (0 : ℝ)) (𝓝 (coeffPair b q)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => C * ‖q k‖) (hq.mul_left C)
  · intro k
    have hcont : ContinuousAt (fun t : ℝ => (Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k * q k) 0 := by
      fun_prop
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hlim
  · filter_upwards [self_mem_nhdsWithin (α := ℝ) (s := Set.Ioi (0 : ℝ))] with t ht k
    have hw : Real.exp (-t * (k.natAbs : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs, mem_Ioi.mp ht])
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg (b k))).trans (by simpa using hb k))
      (norm_nonneg _)



/-- Poisson-smoothed Fourier series at radius parameter t. -/
def poissonSeries {T : ℝ} (b : ℤ → ℂ) (t : ℝ) (x : AddCircle T) : ℂ :=
  ∑' k : ℤ, ((Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k) * AddCircle.fourier k x

/-- Actual weak integral convergence of the Poisson-smoothed Fourier
series, not just its coefficient expression. -/
theorem poissonSeries_weak_limit {T : ℝ} [Fact (0 < T)]
    (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (φ : AddCircle T → ℂ)
    (hφ : Continuous φ)
    (hq : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖)) :
    Tendsto (fun t : ℝ => ∫ x : AddCircle T, poissonSeries b t x * φ x
      ∂AddCircle.haarAddCircle) (𝓝[>] (0 : ℝ)) (𝓝 (circlePair b φ)) := by
  have htend := coeffPair_poisson_limit b (fun k => AddCircle.fourierCoeff φ (-k)) C hb hq
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin (α := ℝ) (s := Set.Ioi (0 : ℝ))] with t ht
  let c : ℤ → ℂ := fun k => (Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k
  have hc : Summable (fun k => ‖c k‖) := by
    have hsum := (poisson_weight_summable t ht).mul_right C
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
    intro k
    change ‖(Real.exp (-t * (k.natAbs : ℝ)) : ℂ) * b k‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb k) (Real.exp_pos _).le
  change circlePair c φ = _
  rw [circlePair_integral_series c φ hc hφ]
  rfl


/-- The Poisson-damped series is continuous for every positive damping parameter. -/
theorem poissonSeries_continuous {T : ℝ} [Fact (0 < T)] (b : ℤ → ℂ)
    (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (t : ℝ) (ht : 0 < t) :
    Continuous (poissonSeries (T := T) b t) := by
  unfold poissonSeries
  apply continuous_tsum
    (u := fun k : ℤ => C * Real.exp (-t * (k.natAbs : ℝ)))
  · intro k
    exact (AddCircle.fourier k).continuous.const_mul _
  · exact (poisson_weight_summable t ht).mul_left C
  · intro k x
    have hnorm : ‖AddCircle.fourier k x‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hnorm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb k) (Real.exp_pos _).le

/-- Local boundary agreement: whenever the Poisson-smoothed function
times a test tends uniformly to a continuous function, the distributional
pairing equals its ordinary integral. -/
theorem circlePair_local_agreement {T : ℝ} [Fact (0 < T)]
    (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (φ g : AddCircle T → ℂ) (hφ : Continuous φ) (hg : Continuous g)
    (hq : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖))
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ x : AddCircle T, ‖poissonSeries b t x * φ x - g x‖ < ε) :
    circlePair b φ = ∫ x, g x ∂AddCircle.haarAddCircle := by
  have h₁ := poissonSeries_weak_limit b C hb φ hφ hq
  have h₂ : Tendsto (fun t : ℝ => ∫ x : AddCircle T, poissonSeries b t x * φ x
      ∂AddCircle.haarAddCircle) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, g x ∂AddCircle.haarAddCircle)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif (ε / 2) (by positivity),
      self_mem_nhdsWithin (α := ℝ) (s := Set.Ioi (0 : ℝ))] with t hdiff ht
    have hfInt := ((poissonSeries_continuous b C hb t ht).mul hφ).integrable_of_hasCompactSupport
      (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
    have hgInt := hg.integrable_of_hasCompactSupport
      (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
    change MeasureTheory.Integrable (fun x => poissonSeries b t x * φ x) AddCircle.haarAddCircle at hfInt
    rw [dist_eq_norm, ← MeasureTheory.integral_sub hfInt hgInt]
    have hbound := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := AddCircle.haarAddCircle) (MeasureTheory.ae_of_all _ (fun x => (hdiff x).le))
    simpa using (hbound.trans_lt (by simpa using (half_lt_self hε)))
  exact tendsto_nhds_unique h₁ h₂


/-- Local support vanishing derived from uniform convergence of localized
radial values to an ordinary continuous product. Analytic continuation off
the singular set is used to obtain this uniform convergence in the paper. -/
theorem rightLimit_vanish_uniform {T : ℝ} [Fact (0 < T)]
    (a b : ℤ → ℂ) (ns : ℕ → ℕ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C)
    (hns : Tendsto (fun j => (ns j : ℤ)) atTop cofinite)
    (hlim : ∀ k, Tendsto (fun j => a ((ns j : ℤ) + k)) atTop (𝓝 (b k)))
    (φ : AddCircle T → ℂ) (hφ : Continuous φ)
    (hq : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖))
    (g : C(AddCircle T, ℂ))
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ x : AddCircle T, ‖poissonSeries a t x * φ x - g x‖ < ε) :
    circlePair b φ = 0 := by
  apply rightLimit_local_vanish a b ns C ha hns hlim φ hq g
  intro n
  let φn : AddCircle T → ℂ := fun x => AddCircle.fourier (-n) x * φ x
  let gn : AddCircle T → ℂ := fun x => AddCircle.fourier (-n) x * g x
  have hφn : Continuous φn := (AddCircle.fourier (-n)).continuous.mul hφ
  have hgn : Continuous gn := (AddCircle.fourier (-n)).continuous.mul g.continuous
  have hqn : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φn (-k)‖) := by
    have haux : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-(k - n))‖) :=
      hq.comp_injective (show Function.Injective (fun k : ℤ => k - n) from fun i j h => by change i - n = j - n at h; omega)
    dsimp only [φn]
    simp_rw [fourierCoeff_character_mul]
    simpa [neg_sub, sub_eq_add_neg, add_comm] using haux
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ x : AddCircle T, ‖poissonSeries a t x * φn x - gn x‖ < ε := by
    intro ε hε
    filter_upwards [hunif ε hε] with t ht x
    have hn : ‖AddCircle.fourier (-n) x‖ = 1 := Circle.norm_coe _
    calc
      _ = ‖AddCircle.fourier (-n) x * (poissonSeries a t x * φ x - g x)‖ := by
        dsimp only [φn, gn]
        congr 1
        ring
      _ = ‖poissonSeries a t x * φ x - g x‖ := by rw [norm_mul, hn, one_mul]
      _ < ε := ht x
  change circlePair a φn = _
  rw [circlePair_local_agreement a C ha φn gn hφn hgn hqn hbound]
  simp [AddCircle.fourierCoeff, gn, smul_eq_mul]

/-- Fourier coefficient on a period of length 2π. -/
def periodicCoeff (φ : ℝ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (show (0 : ℝ) < 2 * Real.pi by positivity) φ k

theorem periodicCoeff_bound (φ : ℝ → ℂ) (C : ℝ) (k : ℤ)
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖φ x‖ ≤ C) :
    ‖periodicCoeff φ k‖ ≤ C := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hbound :
      ‖∫ x in (0 : ℝ)..(2 * Real.pi),
          AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi - 0)) • φ x‖
      ≤ C * |(2 * Real.pi : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [Set.uIoc_of_le hT.le] at hx
      exact ⟨hx.1.le, hx.2⟩
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact hφ x hx'
  unfold periodicCoeff
  rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul]
  have hp : 0 < 2 * Real.pi - 0 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi - 0))]
  calc
    _ ≤ (1 / (2 * Real.pi - 0)) * (C * |2 * Real.pi - 0|) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C := by rw [abs_of_pos hp]; field_simp

/-- One integration by parts for periodic endpoint data; this is the
actual Fourier derivative identity used in the manuscript's preliminary estimate. -/
theorem periodicCoeff_deriv (φ ψ : ℝ → ℂ) (k : ℤ) (hk : k ≠ 0)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    (hper : φ (2 * Real.pi) = φ 0) :
    periodicCoeff φ k = (Complex.I * (k : ℂ))⁻¹ * periodicCoeff ψ k := by
  unfold periodicCoeff
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt _ hk (fun x _ => hφ x)
    (hψ.intervalIntegrable 0 (2 * Real.pi))]
  rw [hper]
  simp only [sub_self, mul_zero, zero_sub, Complex.ofReal_zero,
    sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hkn : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Two integrations by parts imply the coefficient decay for a C² periodic
test, expressed using a bound on its second derivative. -/
theorem periodicCoeff_quadratic (φ ψ χ : ℝ → ℂ) (k : ℤ) (hk : k ≠ 0) (C : ℝ)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : ∀ x, HasDerivAt ψ (χ x) x)
    (hχ : Continuous χ)
    (hpφ : φ (2 * Real.pi) = φ 0) (hpψ : ψ (2 * Real.pi) = ψ 0)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖χ x‖ ≤ C) :
    ‖periodicCoeff φ k‖ ≤ C * (1 / (k : ℝ) ^ 2) := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr
    (fun x => (hψ x).continuousAt)
  rw [periodicCoeff_deriv φ ψ k hk hφ hcont hpφ,
    periodicCoeff_deriv ψ χ k hk hψ hχ hpψ]
  simp only [norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_intCast]
  rw [← mul_assoc]
  have h : ‖periodicCoeff χ k‖ ≤ C := periodicCoeff_bound χ C k hb
  calc
    _ ≤ (|((k : ℤ) : ℝ)|⁻¹ * |((k : ℤ) : ℝ)|⁻¹) * C :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (1 / (k : ℝ) ^ 2) := by
      rw [← mul_inv, ← sq, sq_abs, one_div]
      ring

/-- Absolute summability of the Fourier coefficients of a twice
differentiable periodic test with a bounded second derivative. -/
theorem periodicCoeff_summable (φ ψ χ : ℝ → ℂ) (C : ℝ)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : ∀ x, HasDerivAt ψ (χ x) x)
    (hχ : Continuous χ)
    (hpφ : φ (2 * Real.pi) = φ 0) (hpψ : ψ (2 * Real.pi) = ψ 0)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖χ x‖ ≤ C) :
    Summable (fun k : ℤ => ‖periodicCoeff φ k‖) := by
  let g : ℤ → ℝ := fun k => (if k = 0 then ‖periodicCoeff φ 0‖ else 0) +
       C * (1 / (k : ℝ) ^ 2)
  have hs : Summable g := by
    apply Summable.add
    · apply summable_of_ne_finset_zero (s := {0})
      intro k hk
      have hk' : k ≠ 0 := by simpa using hk
      simp [hk']
    · exact (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left C
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  by_cases hk : k = 0
  · simp [g, hk]
  · simp only [g, hk, ite_false, zero_add]
    exact periodicCoeff_quadratic φ ψ χ k hk C hφ hψ hχ hpφ hpψ hb


/-- The interval Fourier coefficients of a genuine periodic test coincide
with its Fourier coefficients on AddCircle. -/
theorem periodicCoeff_eq_circle (φ : AddCircle (2 * Real.pi) → ℂ)
    (k : ℤ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    periodicCoeff (fun x : ℝ => φ (x : AddCircle (2 * Real.pi))) k =
      AddCircle.fourierCoeff φ k := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  unfold periodicCoeff
  rw [AddCircle.fourierCoeffOn_eq_integral,
      AddCircle.fourierCoeff_eq_intervalIntegral φ k 0]
  simp

/-- In the true circle model, every periodic C² test has absolutely
summable Fourier coefficients, including the reflected coefficients
used in the distributional pairing. -/
theorem smoothCircleCoeff_summable (φ : AddCircle (2 * Real.pi) → ℂ)
    (ψ χ : ℝ → ℂ) (C : ℝ)
    (hφ : ∀ x, HasDerivAt (fun u : ℝ => φ (u : AddCircle (2 * Real.pi))) (ψ x) x)
    (hψ : ∀ x, HasDerivAt ψ (χ x) x) (hχ : Continuous χ)
    (hpφ : φ ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      φ ((0 : ℝ) : AddCircle (2 * Real.pi)))
    (hpψ : ψ (2 * Real.pi) = ψ 0)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖χ x‖ ≤ C) :
    letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hs := periodicCoeff_summable (fun x : ℝ => φ (x : AddCircle (2 * Real.pi)))
     ψ χ C hφ hψ hχ hpφ hpψ hb
  simp_rw [periodicCoeff_eq_circle φ] at hs
  exact hs.comp_injective neg_injective

end RansfordFourier

#print axioms RansfordFourier.coeffPair_summable
#print axioms RansfordFourier.coeffPair_bound
#print axioms RansfordFourier.coeffPair_add
#print axioms RansfordFourier.coeffPair_smul
#print axioms RansfordFourier.coeffPair_tendsto
#print axioms RansfordFourier.coeffPair_right_limit
#print axioms RansfordFourier.circlePair_monomial
#print axioms RansfordFourier.circlePair_nonzero
#print axioms RansfordFourier.poisson_weight_summable
#print axioms RansfordFourier.coeffPair_poisson_limit
#print axioms RansfordFourier.periodicCoeff_bound
#print axioms RansfordFourier.periodicCoeff_deriv
#print axioms RansfordFourier.periodicCoeff_quadratic
#print axioms RansfordFourier.periodicCoeff_summable
#print axioms RansfordFourier.fourier_neg_nat
#print axioms RansfordFourier.insideCoeff_summable
#print axioms RansfordFourier.insideKernel_fourier
#print axioms RansfordFourier.insideCauchy_pair
#print axioms RansfordFourier.fourier_pos_nat
#print axioms RansfordFourier.outsideCoeff_summable
#print axioms RansfordFourier.outsideKernel_fourier
#print axioms RansfordFourier.outsideCauchy_pair
#print axioms RansfordFourier.fourierCoeff_character_mul
#print axioms RansfordFourier.circlePair_modulate
#print axioms RansfordFourier.circlePair_integral_series
#print axioms RansfordFourier.circleCoeff_decay
#print axioms RansfordFourier.rightLimit_local_vanish
#print axioms RansfordFourier.poissonSeries_weak_limit
#print axioms RansfordFourier.periodicCoeff_eq_circle
#print axioms RansfordFourier.smoothCircleCoeff_summable
#print axioms RansfordFourier.poissonSeries_continuous
#print axioms RansfordFourier.circlePair_local_agreement
#print axioms RansfordFourier.rightLimit_vanish_uniform
