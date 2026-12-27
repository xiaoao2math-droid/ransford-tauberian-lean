import RansfordGluing
import RansfordWiener

/-!
# Manuscript Corollary 1.2: Fourier-cutoff argument (not Riesz substitution).
This file addresses lines 498–531 of Manuscript.tex.
-/
open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

/-- Fourier coefficients of the product of a distribution with a test. -/
def mulDist (b : ℤ → ℂ) (φ : Test) (s : ℤ) : ℂ :=
  pairing b (testMul (testMonomial (-s)) φ)

theorem mulDist_conv (b : ℤ → ℂ) (φ : Test) (s : ℤ) :
    mulDist b φ s = ∑' k : ℤ, b (s-k) * AddCircle.fourierCoeff φ k := by
  change (∑' k : ℤ, b k * AddCircle.fourierCoeff (fun x => AddCircle.fourier (-s) x * φ x) (-k)) = _
  simp_rw [RansfordFourier.fourierCoeff_character_mul]
  let f : ℤ → ℂ := fun k => b k * AddCircle.fourierCoeff φ (-k - -s)
  have h := ((Equiv.neg ℤ).trans (Equiv.addRight s)).tsum_eq f
  rw [← h]
  apply tsum_congr
  intro k
  change b (-k+s) * AddCircle.fourierCoeff φ (-(-k+s) - -s) = _
  rw [show -k+s = s-k by omega, show -(s-k) - -s = k by omega]

/-- Manuscript's uniform dominated-convolution bound. q may be chosen as
C/(1+k²), or any summable nonnegative envelope. -/
theorem uniform_convolution_decay (b : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C) (hzero : Tendsto b cofinite (𝓝 0))
    (q : ℤ → ℝ) (hq : Summable q) (hq0 : ∀ k, 0 ≤ q k)
    (X : Set Ransford.Support.Angle) (m : Ransford.Support.Angle → Test)
    (hm : ∀ x ∈ X, ∀ k, ‖AddCircle.fourierCoeff (m x) k‖ ≤ q k) :
    TendstoUniformlyOn (fun s x => mulDist b (m x) s) (fun _ => 0) cofinite X := by
  have ht : Tendsto (fun s : ℤ => ∑' k : ℤ, ‖b (s-k)‖ * q k) cofinite (𝓝 0) := by
    have h : Tendsto (fun s : ℤ => ∑' k : ℤ, ‖b (s-k)‖ * q k) cofinite
        (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
      apply tendsto_tsum_of_dominated_convergence (bound := fun k : ℤ => C * q k) (hq.mul_left C)
      · intro k
        have hsub : Tendsto (fun s : ℤ => s-k) cofinite cofinite :=
          (Equiv.addRight (-k)).injective.tendsto_cofinite
        simpa using ((hzero.comp hsub).norm).mul_const (q k)
      · exact Eventually.of_forall fun s k => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hq0 k))]
          exact mul_le_mul_of_nonneg_right (hb _) (hq0 k)
    simpa using h
  have hsum (s : ℤ) : Summable (fun k : ℤ => ‖b (s-k)‖ * q k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (hq0 k))
      (fun k => mul_le_mul_of_nonneg_right (hb _) (hq0 k)) (hq.mul_left C)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with s hs x hx
  have hterm (k : ℤ) : ‖b (s-k) * AddCircle.fourierCoeff (m x) k‖ ≤ ‖b (s-k)‖ * q k := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm x hx k) (norm_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum s)
  have hbound : ‖mulDist b (m x) s‖ ≤ ∑' k : ℤ, ‖b (s-k)‖ * q k := by
    rw [mulDist_conv]
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hterm (hsum s))
  rw [dist_comm, dist_zero_right]
  exact hbound.trans_lt (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun k => mul_nonneg (norm_nonneg _) (hq0 k)))] at hs
    exact hs)

/-- A single test preserves coefficient decay. -/
theorem mulDist_decay (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (hzero : Tendsto b cofinite (𝓝 0)) (φ : Test) :
    Tendsto (mulDist b φ) cofinite (𝓝 0) := by
  let x : Ransford.Support.Angle := 0
  have h := uniform_convolution_decay b C hb hzero
      (fun k => ‖AddCircle.fourierCoeff φ k‖) (coef_summable φ) (fun _ => norm_nonneg _)
      {x} (fun _ => φ) (fun _ _ _ => le_rfl)
  exact h.tendsto_at (mem_singleton x)

def testScale (c : ℂ) (φ : Test) : Test where
  f := fun x => c * φ x
  cont := φ.cont.const_mul _
  smooth := contDiff_const.mul φ.smooth

@[simp] theorem testScale_apply (c : ℂ) (φ : Test) (x : Ransford.Support.Angle) :
    testScale c φ x = c * φ x := rfl

theorem pairing_scale (b : ℤ → ℂ) (c : ℂ) (φ : Test) :
    pairing b (testScale c φ) = c * pairing b φ := by
  change (∑' k : ℤ, b k * AddCircle.fourierCoeff (fun x => c * φ x) (-k)) =
    c * ∑' k : ℤ, b k * AddCircle.fourierCoeff φ (-k)
  simp_rw [AddCircle.fourierCoeff_const_mul]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

theorem pairing_sub (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (φ ψ : Test) :
    pairing b (testSub φ ψ) = pairing b φ - pairing b ψ := by
  have he : testSub φ ψ = testAdd φ (testScale (-1) ψ) :=
    DFunLike.ext _ _ fun x => by change φ x - ψ x = φ x + (-1) * ψ x; ring
  rw [he, pairing_add b C hb, pairing_scale]
  ring

def dirichlet (N : ℕ) (x : Ransford.Support.Angle) : Test :=
  testSum (Finset.range (2*N+1)) (fun j =>
    testScale (AddCircle.fourier ((j : ℤ)-(N : ℤ)) x)
      (testMonomial (-((j : ℤ)-(N : ℤ)))))

/-- Finite telescoping identity for the Dirichlet kernel, including the
removable zero at θ=x. -/
theorem dirichlet_factor (N : ℕ) (x y : Ransford.Support.Angle) :
    (1-unitChar x*invChar y)*dirichlet N x y =
      AddCircle.fourier (-(N : ℤ)) x * AddCircle.fourier (N : ℤ) y -
      AddCircle.fourier ((N : ℤ)+1) x * AddCircle.fourier (-((N : ℤ)+1)) y := by
  let f : ℕ → ℂ := fun j => AddCircle.fourier ((j : ℤ)-(N : ℤ)) x *
      AddCircle.fourier (-((j : ℤ)-(N : ℤ))) y
  have hnext (j : ℕ) : unitChar x*invChar y*f j = f (j+1) := by
    change AddCircle.fourier 1 x * AddCircle.fourier (-1) y *
      (AddCircle.fourier ((j : ℤ)-(N : ℤ)) x * AddCircle.fourier (-((j : ℤ)-(N : ℤ))) y) = _
    calc
      _ = (AddCircle.fourier 1 x * AddCircle.fourier ((j : ℤ)-(N : ℤ)) x) *
          (AddCircle.fourier (-1) y * AddCircle.fourier (-((j : ℤ)-(N : ℤ))) y) := by ring
      _ = f (j+1) := by
        rw [← AddCircle.fourier_add, ← AddCircle.fourier_add]
        unfold f
        push_cast
        rw [show 1 + ((j : ℤ)-(N : ℤ)) = (j : ℤ)+1-(N : ℤ) by omega,
          show -1 + -((j : ℤ)-(N : ℤ)) = -((j : ℤ)+1-(N : ℤ)) by omega]
  have htel (n : ℕ) : ∑ j ∈ Finset.range n, (f j-f (j+1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  change (1-unitChar x*invChar y) * (∑ j ∈ Finset.range (2*N+1), f j) = _
  rw [Finset.mul_sum]
  simp_rw [sub_mul, one_mul, hnext]
  rw [htel]
  unfold f
  push_cast
  rw [show ((2 : ℤ)*(N : ℤ)+1)-(N : ℤ) = (N : ℤ)+1 by omega]
  simp

/-- The Dirichlet identity in the manuscript. The hypotheses express
V=ηV and m=η/(1-e^{i(x-θ)}) with a removable zero. -/
theorem dirichlet_pair (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (η m : Test) (x : Ransford.Support.Angle) (N : ℕ)
    (hη : ∀ φ : Test, pairing b (testMul η φ) = pairing b φ)
    (hm : ∀ y, (1-unitChar x*invChar y)*m y = η y) :
    (∑ j ∈ Finset.range (2*N+1), b ((j : ℤ)-(N : ℤ)) *
      AddCircle.fourier ((j : ℤ)-(N : ℤ)) x) =
    AddCircle.fourier (-(N : ℤ)) x * mulDist b m (-(N : ℤ)) -
      AddCircle.fourier ((N : ℤ)+1) x * mulDist b m ((N : ℤ)+1) := by
  have hsum : pairing b (dirichlet N x) =
      ∑ j ∈ Finset.range (2*N+1), b ((j : ℤ)-(N : ℤ)) *
      AddCircle.fourier ((j : ℤ)-(N : ℤ)) x := by
    unfold dirichlet
    rw [pairing_sum _ _ b C hb]
    apply Finset.sum_congr rfl
    intro j _
    rw [pairing_scale, pairing_monomial]
    ring
  rw [← hsum, ← hη (dirichlet N x)]
  have he : testMul η (dirichlet N x) =
      testSub
        (testScale (AddCircle.fourier (-(N : ℤ)) x)
          (testMul (testMonomial (N : ℤ)) m))
        (testScale (AddCircle.fourier ((N : ℤ)+1) x)
          (testMul (testMonomial (-((N : ℤ)+1))) m)) := by
    apply DFunLike.ext
    intro y
    simp only [testMul_apply, testSub_apply, testScale_apply]
    rw [← hm y]
    calc
      _ = ((1-unitChar x*invChar y)*dirichlet N x y)*m y := by ring
      _ = _ := by
        rw [dirichlet_factor]
        change _ = AddCircle.fourier (-(N : ℤ)) x * (AddCircle.fourier (N : ℤ) y*m y) -
          AddCircle.fourier ((N : ℤ)+1) x * (AddCircle.fourier (-((N : ℤ)+1)) y*m y)
        ring
  rw [he, pairing_sub b C hb, pairing_scale, pairing_scale]
  unfold mulDist
  simp

/-- Uniform decay of the two endpoint terms in the manuscript. -/
theorem singular_sums_zero (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (X : Set Ransford.Support.Angle) (η : Test) (m : Ransford.Support.Angle → Test)
    (hη : ∀ φ : Test, pairing b (testMul η φ) = pairing b φ)
    (hm : ∀ x ∈ X, ∀ y, (1-unitChar x*invChar y)*m x y = η y)
    (hdecay : TendstoUniformlyOn (fun s x => mulDist b (m x) s) (fun _ => 0) cofinite X) :
    TendstoUniformlyOn
      (fun N x => ∑ j ∈ Finset.range (2*N+1), b ((j : ℤ)-(N : ℤ)) *
        AddCircle.fourier ((j : ℤ)-(N : ℤ)) x) (fun _ => 0) atTop X := by
  have ht₁ : Tendsto (fun n : ℕ => -(n : ℤ)) atTop cofinite := by
    have hi : Function.Injective (fun n : ℕ => -(n : ℤ)) :=
      neg_injective.comp Nat.cast_injective
    exact hi.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop])
  have ht₂ : Tendsto (fun n : ℕ => (n : ℤ)+1) atTop cofinite := by
    have hi : Function.Injective (fun n : ℕ => (n : ℤ)+1) := by
      intro n j h
      change (n : ℤ)+1 = (j : ℤ)+1 at h
      omega
    exact hi.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop])
  rw [Metric.tendstoUniformlyOn_iff] at hdecay ⊢
  intro ε hε
  filter_upwards [ht₁.eventually (hdecay (ε/2) (by positivity)),
    ht₂.eventually (hdecay (ε/2) (by positivity))] with N hN₁ hN₂ x hx
  rw [dirichlet_pair b C hb η (m x) x N hη (hm x hx), dist_comm, dist_zero_right]
  have h₁ := hN₁ x hx
  have h₂ := hN₂ x hx
  rw [dist_comm, dist_zero_right] at h₁ h₂
  apply (norm_sub_le _ _).trans_lt
  rw [norm_mul, norm_mul, show ‖AddCircle.fourier (-(N : ℤ)) x‖ = 1 from Circle.norm_coe _,
    show ‖AddCircle.fourier ((N : ℤ)+1) x‖ = 1 from Circle.norm_coe _, one_mul, one_mul]
  linarith

/-- Combine the two manuscript Fourier estimates with the uniform C²
bound. This gives exactly the denominator 1+k² used in the article. -/
theorem test_quadratic_bound (φ : Test) (C : ℝ) (hC : 0 ≤ C)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) (2*Real.pi), ‖φ (t : Ransford.Support.Angle)‖ ≤ C)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) (2*Real.pi),
      ‖deriv (deriv (fun u : ℝ => φ (u : Ransford.Support.Angle))) t‖ ≤ C)
    (k : ℤ) : ‖AddCircle.fourierCoeff φ k‖ ≤ 2*C/(1+(k : ℝ)^2) := by
  let f : ℝ → ℂ := fun t => φ (t : Ransford.Support.Angle)
  have hf : ContDiff ℝ 2 f := φ.smooth
  have hfd := hf.differentiable (by norm_num)
  have hdd := hf.differentiable_deriv_two
  have hχ : Continuous (deriv (deriv f)) := by
    have h := hf.deriv' (n := 1)
    exact h.continuous_deriv_one
  have hper : ∀ x : ℝ, f (x+2*Real.pi) = f x := by intro x; simp [f]
  have hdp : deriv f (2*Real.pi) = deriv f 0 := by
    have hfun : (fun x => f (x+2*Real.pi)) = f := funext hper
    have hd := deriv_comp_add_const f (2*Real.pi) (x := (0 : ℝ))
    rw [hfun, zero_add] at hd
    exact hd.symm
  rw [← RansfordFourier.periodicCoeff_eq_circle φ]
  change ‖RansfordFourier.periodicCoeff f k‖ ≤ _
  by_cases hk : k = 0
  · subst k
    norm_num
    exact (RansfordFourier.periodicCoeff_bound f C 0 h₀).trans (by linarith)
  · have h := RansfordFourier.periodicCoeff_quadratic f (deriv f) (deriv (deriv f)) k hk C
        (fun x => (hfd x).hasDerivAt) (fun x => (hdd x).hasDerivAt) hχ
        (by simpa using hper 0) hdp h₂
    refine h.trans ?_
    have hkabs : 1 ≤ |(k : ℝ)| := by
      rcases lt_or_gt_of_ne hk with hn | hp
      · rw [abs_of_neg (by exact_mod_cast hn : (k : ℝ) < 0)]
        exact_mod_cast (show (1 : ℤ) ≤ -k by omega)
      · rw [abs_of_pos (by exact_mod_cast hp : (0 : ℝ) < (k : ℝ))]
        exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hk2 : 1 ≤ (k : ℝ)^2 := by nlinarith [sq_abs (k : ℝ)]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hk2)]

theorem quadratic_envelope_summable (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k : ℤ => 2*C/(1+(k : ℝ)^2)) := by
  let q : ℤ → ℝ := fun k => (if k = 0 then 2*C else 0) + 2*C * (1/(k : ℝ)^2)
  have hq : Summable q := by
    apply Summable.add
    · apply summable_of_ne_finset_zero (s := {0})
      intro k hk
      have hn : k ≠ 0 := by simpa using hk
      simp [hn]
    · exact (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  apply Summable.of_nonneg_of_le (fun k => by positivity) ?_ hq
  intro k
  by_cases hk : k = 0
  · simp [q,hk]
  · simp only [q,hk,ite_false,zero_add]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

def symSums (b : ℤ → ℂ) (N : ℕ) (x : Ransford.Support.Angle) : ℂ :=
  ∑ j ∈ Finset.range (2*N+1), b ((j : ℤ)-(N : ℤ)) *
      AddCircle.fourier ((j : ℤ)-(N : ℤ)) x

theorem symSums_eq_finset (b : ℤ → ℂ) (N : ℕ) (x : Ransford.Support.Angle) :
    symSums b N x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b k * AddCircle.fourier k x := by
  classical
  have he : (Finset.range (2*N+1)).image (fun j : ℕ => (j : ℤ)-(N : ℤ)) =
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · rintro ⟨h₁,h₂⟩
      exact ⟨(k+(N : ℤ)).toNat, by omega, by omega⟩
  rw [← he, Finset.sum_image]
  · rfl
  · intro a _ c _ h
    change (a : ℤ)-(N : ℤ) = (c : ℤ)-(N : ℤ) at h
    omega

theorem symSums_regular (φ : Test) :
    TendstoUniformlyOn (symSums (AddCircle.fourierCoeff φ)) φ atTop (univ : Set Ransford.Support.Angle) := by
  classical
  have ht : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    let n := ∑ k ∈ s, k.natAbs
    filter_upwards [eventually_ge_atTop n] with N hN
    intro k hk
    have hkn : k.natAbs ≤ N := (Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) hk).trans hN
    simp only [Finset.mem_Icc]
    omega
  have h := tendstoUniformlyOn_tsum (coef_summable φ) (s := (univ : Set Ransford.Support.Angle))
    (f := fun k x => AddCircle.fourierCoeff φ k * AddCircle.fourier k x) (fun k x _ => by
      rw [norm_mul, show ‖AddCircle.fourier k x‖ = 1 from Circle.norm_coe _, mul_one])
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [ht.eventually (h ε hε)] with N hN x hx
  rw [symSums_eq_finset, ← Fourier_recover φ x]
  exact hN x hx

theorem extended_coeff_decay (a : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (extendCoeffs a) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds] at ha ⊢
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ha ε hε)
  have he : ∀ᶠ (k : ℤ) in cofinite, k ∉ Finset.Icc (0 : ℤ) (n : ℤ) := by
    exact (Finset.finite_toSet _).compl_mem_cofinite
  filter_upwards [he] with k hk
  by_cases h : 0 ≤ k
  · simp only [Finset.mem_Icc, not_and] at hk
    unfold extendCoeffs
    rw [ite_eq_left h]
    exact hn _ (by have := hk h; omega)
  · rw [extendCoeffs, ite_eq_right h]
    simpa using hε

theorem symSums_Taylor (a : ℕ → ℂ) (N : ℕ) (x : Ransford.Support.Angle) :
    symSums (extendCoeffs a) N x = Ransford.partialSum a (N+1) (ζ x) := by
  rw [symSums_eq_finset]
  unfold Ransford.partialSum
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 0 (N : ℤ) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hsplit, Finset.sum_union]
  · have hz : ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1),
        extendCoeffs a k * AddCircle.fourier k x = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [extendCoeffs, ite_eq_right (by omega : ¬ 0 ≤ k), zero_mul]
    rw [hz,zero_add]
    have he : (Finset.range (N+1)).image (fun k : ℕ => (k : ℤ)) =
        Finset.Icc 0 (N : ℤ) := by
      ext k
      simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
      constructor
      · rintro ⟨j,hj,rfl⟩; omega
      · intro hk; exact ⟨k.toNat,by omega,by omega⟩
    rw [← he, Finset.sum_image (Nat.cast_injective.injOn)]
    apply Finset.sum_congr rfl
    intro j _
    rw [extendCoeffs, ite_eq_left (by omega : (0 : ℤ) ≤ j), Int.toNat_natCast,
      RansfordFourier.fourier_pos_nat]
    rfl
  · apply Finset.disjoint_left.mpr
    intro k h₁ h₂
    simp only [Finset.mem_Icc] at h₁ h₂
    omega

/-- This is the final sum of the regular and singular portions of the
manuscript proof; the actual cutoff construction is supplied separately. -/
theorem cutoff_conclusion (a : ℕ → ℂ) (φ : Test) (X : Set Ransford.Support.Angle)
    (hV : TendstoUniformlyOn
      (symSums (fun k => extendCoeffs a k - AddCircle.fourierCoeff φ k))
      (fun _ => 0) atTop X) :
    TendstoUniformlyOn (fun N x => Ransford.partialSum a (N+1) (ζ x)) φ atTop X := by
  have hreg := symSums_regular φ
  rw [Metric.tendstoUniformlyOn_iff] at hreg hV ⊢
  intro ε hε
  filter_upwards [hreg (ε/2) (by positivity), hV (ε/2) (by positivity)] with N hN₁ hN₂ x hx
  rw [← symSums_Taylor, dist_comm, dist_eq_norm]
  have he : symSums (extendCoeffs a) N x - φ x =
      symSums (fun k => extendCoeffs a k - AddCircle.fourierCoeff φ k) N x +
      (symSums (AddCircle.fourierCoeff φ) N x - φ x) := by
    unfold symSums
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  have h₁ := hN₁ x (mem_univ x)
  have h₂ := hN₂ x hx
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  simp only [sub_zero] at h₂
  exact (norm_add_le _ _).trans_lt (by linarith)

end Ransford.Manuscript
#print axioms Ransford.Manuscript.mulDist_conv
#print axioms Ransford.Manuscript.uniform_convolution_decay
#print axioms Ransford.Manuscript.mulDist_decay

#print axioms Ransford.Manuscript.pairing_scale
#print axioms Ransford.Manuscript.pairing_sub
#print axioms Ransford.Manuscript.dirichlet_factor
#print axioms Ransford.Manuscript.dirichlet_pair

#print axioms Ransford.Manuscript.singular_sums_zero

#print axioms Ransford.Manuscript.test_quadratic_bound
#print axioms Ransford.Manuscript.quadratic_envelope_summable

#print axioms Ransford.Manuscript.symSums_eq_finset
#print axioms Ransford.Manuscript.symSums_regular
#print axioms Ransford.Manuscript.extended_coeff_decay
#print axioms Ransford.Manuscript.symSums_Taylor
#print axioms Ransford.Manuscript.cutoff_conclusion
