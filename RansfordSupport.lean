import RansfordFourier
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The circle distribution support as a support of the Fourier functional
The distribution is of finite order; C² tests suffice for the present
bounded-coefficient setting. Smooth cutoff functions are included.
-/
open Set Filter Topology Complex MeasureTheory Metric
open scoped Topology
noncomputable section
namespace Ransford.Support

abbrev Angle := AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

structure Test where
  f : Angle → ℂ
  cont : Continuous f
  smooth : ContDiff ℝ 2 (fun x : ℝ => f (x : Angle))

instance : FunLike Test Angle ℂ where
  coe := Test.f
  coe_injective := by
    intro x y h
    cases x
    cases y
    congr

/-- The lift of a C² circle test has summable Fourier coefficients. -/
theorem test_summable (φ : Test) :
    Summable (fun k : ℤ => ‖AddCircle.fourierCoeff φ (-k)‖) := by
  let f : ℝ → ℂ := fun x => φ (x : Angle)
  have hf : ContDiff ℝ 2 f := φ.smooth
  have hfd := hf.differentiable (by norm_num)
  have hdd := hf.differentiable_deriv_two
  have hχ : Continuous (deriv (deriv f)) := by
    have h := hf.deriv' (n := 1)
    exact h.continuous_deriv_one
  have hper : ∀ x : ℝ, f (x + 2*Real.pi) = f x := by
    intro x
    simp [f]
  have hdp : deriv f (2*Real.pi) = deriv f 0 := by
    have hfun : (fun x => f (x+2*Real.pi)) = f := funext hper
    have hd := deriv_comp_add_const f (2*Real.pi) (x := (0 : ℝ))
    rw [hfun, zero_add] at hd
    exact hd.symm
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2*Real.pi))).exists_bound_of_continuousOn hχ.continuousOn
  exact RansfordFourier.smoothCircleCoeff_summable φ (deriv f) (deriv (deriv f)) C
    (fun x => (hfd x).hasDerivAt) (fun x => (hdd x).hasDerivAt) hχ
    (by simpa [f] using hper 0) hdp hC

def pairing (b : ℤ → ℂ) (φ : Test) : ℂ := RansfordFourier.circlePair b φ

def support (b : ℤ → ℂ) : Set Angle := Distribution.dsupport (pairing b)

/-- This really is the distributional support in the abstract Mathlib sense. -/
theorem support_closed (b : ℤ → ℂ) : IsClosed (support b) :=
  Distribution.isClosed_dsupport

theorem support_local_iff (b : ℤ → ℂ) (x : Angle) :
    x ∉ support b ↔ ∃ U : Set Angle, IsOpen U ∧ x ∈ U ∧
      ∀ φ : Test, tsupport φ ⊆ U → pairing b φ = 0 := by
  rw [support, Distribution.notMem_dsupport_iff]
  simp [Distribution.IsVanishingOn, and_assoc, and_comm]

def testAdd (φ ψ : Test) : Test where
  f := fun x => φ x + ψ x
  cont := φ.cont.add ψ.cont
  smooth := φ.smooth.add ψ.smooth

def testMul (φ ψ : Test) : Test where
  f := fun x => φ x * ψ x
  cont := φ.cont.mul ψ.cont
  smooth := φ.smooth.mul ψ.smooth

def testOne : Test where
  f := fun _ => 1
  cont := continuous_const
  smooth := contDiff_const

def testZero : Test where
  f := fun _ => 0
  cont := continuous_const
  smooth := contDiff_const

def testSub (φ ψ : Test) : Test where
  f := fun x => φ x - ψ x
  cont := φ.cont.sub ψ.cont
  smooth := φ.smooth.sub ψ.smooth

def testDiv (φ ψ : Test) (h : ∀ x, ψ x ≠ 0) : Test where
  f := fun x => φ x / ψ x
  cont := φ.cont.div ψ.cont h
  smooth := by simpa only [div_eq_mul_inv, Pi.inv_apply] using! φ.smooth.mul (ψ.smooth.inv (fun x => h (x : Angle)))

@[simp] theorem testAdd_apply (φ ψ : Test) (x : Angle) : testAdd φ ψ x = φ x + ψ x := rfl
@[simp] theorem testMul_apply (φ ψ : Test) (x : Angle) : testMul φ ψ x = φ x * ψ x := rfl
@[simp] theorem testZero_apply (x : Angle) : testZero x = 0 := rfl
@[simp] theorem testOne_apply (x : Angle) : testOne x = 1 := rfl
@[simp] theorem testSub_apply (φ ψ : Test) (x : Angle) : testSub φ ψ x = φ x - ψ x := rfl
@[simp] theorem testDiv_apply (φ ψ : Test) (h : ∀ x, ψ x ≠ 0) (x : Angle) : testDiv φ ψ h x = φ x / ψ x := rfl

theorem pairing_add (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C) (φ ψ : Test) :
    pairing b (testAdd φ ψ) = pairing b φ + pairing b ψ := by
  have hφ := φ.cont.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hψ := ψ.cont.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  unfold pairing RansfordFourier.circlePair
  have he : (fun k : ℤ => AddCircle.fourierCoeff (testAdd φ ψ) (-k)) =
      (fun k : ℤ => AddCircle.fourierCoeff φ (-k)) + (fun k : ℤ => AddCircle.fourierCoeff ψ (-k)) := by
    funext k
    exact congrFun (AddCircle.fourierCoeff_add hφ hψ) (-k)
  rw [he]
  exact RansfordFourier.coeffPair_add b _ _ C hb (test_summable φ) (test_summable ψ)

theorem pairing_zero (b : ℤ → ℂ) : pairing b testZero = 0 := by
  simp [pairing, RansfordFourier.circlePair, RansfordFourier.coeffPair, AddCircle.fourierCoeff, testZero_apply]

def testMonomial (k : ℤ) : Test where
  f := AddCircle.fourier k
  cont := (AddCircle.fourier k).continuous
  smooth := by
    simp_rw [AddCircle.fourier_coe_apply]
    have hreal : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop

theorem pairing_monomial (b : ℤ → ℂ) (k : ℤ) : pairing b (testMonomial (-k)) = b k :=
  RansfordFourier.circlePair_monomial b k

/-- The first circle character embeds the circle in the complex plane. -/
theorem fourierOne_injective : Function.Injective (AddCircle.fourier (T := 2*Real.pi) 1) := by
  intro x y h
  simp only [AddCircle.fourier_apply, one_zsmul] at h
  exact AddCircle.injective_toCircle (by positivity : 2*Real.pi ≠ 0) (Subtype.ext h)

/-- A genuine smooth circle cutoff supported in a given open neighborhood.
It takes the value one at the center and is everywhere nonnegative. -/
theorem exists_test_bump (U : Set Angle) (hU : IsOpen U) (x : Angle) (hx : x ∈ U) :
    ∃ χ : Test, tsupport χ ⊆ U ∧ χ x = 1 ∧ ∀ y, 0 ≤ (χ y).re ∧ (χ y).im = 0 := by
  let f : Angle → ℂ := AddCircle.fourier 1
  have hf : Continuous f := (AddCircle.fourier (T := 2*Real.pi) 1).continuous
  have hcl : IsClosed (f '' Uᶜ) := (hU.isClosed_compl.isCompact.image hf).isClosed
  have hx' : f x ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨y, hy, hfy⟩
    exact hy (fourierOne_injective hfy ▸ hx)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (f x) hx'
  let B : ContDiffBump (f x) := ⟨r/4, r/2, by positivity, by linarith⟩
  let χ : Test := {
    f := fun y => (B (f y) : ℂ)
    cont := Complex.continuous_ofReal.comp (B.continuous.comp hf)
    smooth := by
      apply Complex.ofRealCLM.contDiff.comp
      apply B.contDiff.comp
      change ContDiff ℝ 2 (fun t : ℝ => AddCircle.fourier (T := 2*Real.pi) 1 (t : Angle))
      simp_rw [AddCircle.fourier_coe_apply]
      have hreal : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
      fun_prop
  }
  have hsup : tsupport χ ⊆ f ⁻¹' closedBall (f x) (r/2) := by
    apply closure_minimal ?_ (isClosed_closedBall.preimage hf)
    intro y hy
    rw [mem_preimage]
    apply ball_subset_closedBall
    change f y ∈ ball (f x) B.rOut
    rw [← B.support_eq]
    intro hz
    exact hy (by change (B (f y) : ℂ) = 0; rw [hz, Complex.ofReal_zero])
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro y hy
    have hy' := hsup hy
    have hb : f y ∈ ball (f x) r := by
      exact closedBall_subset_ball (by linarith : r/2 < r) hy'
    by_contra hyn
    exact (hball hb) ⟨y, hyn, rfl⟩
  · change (B (f x) : ℂ) = 1
    rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)]
    simp
  · intro y
    change 0 ≤ ((B (f y) : ℂ)).re ∧ ((B (f y) : ℂ)).im = 0
    exact ⟨by simpa using B.nonneg' (f y), by simp⟩

def testSum {ι : Type*} (s : Finset ι) (f : ι → Test) : Test where
  f := fun x => ∑ i ∈ s, f i x
  cont := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact continuous_const
    | insert i s hi ih => simpa [Finset.sum_insert hi, Pi.add_apply] using! (f i).cont.add ih
  smooth := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact contDiff_const
    | insert i s hi ih => simpa [Finset.sum_insert hi, Pi.add_apply] using! (f i).smooth.add ih

@[simp] theorem testSum_apply {ι : Type*} (s : Finset ι) (f : ι → Test) (x : Angle) :
    testSum s f x = ∑ i ∈ s, f i x := rfl

theorem pairing_sum {ι : Type*} (s : Finset ι) (f : ι → Test) (b : ℤ → ℂ) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C) : pairing b (testSum s f) = ∑ i ∈ s, pairing b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : testSum ∅ f = testZero := DFunLike.ext _ _ fun x => by simp
    rw [he, pairing_zero, Finset.sum_empty]
  | insert i s hi ih =>
    have he : testSum (insert i s) f = testAdd (f i) (testSum s f) :=
      DFunLike.ext _ _ fun x => by simp [Finset.sum_insert hi]
    rw [he, pairing_add b C hb, ih, Finset.sum_insert hi]

/-- A local vanishing condition on an open cover of the topological
support of a test implies the global pairing is zero. The proof constructs
a finite smooth partition using the actual circle bump functions. -/
theorem pairing_vanish_disjoint_support (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (φ : Test) (hdisj : Disjoint (tsupport φ) (support b)) :
    pairing b φ = 0 := by
  classical
  have hloc (x : Angle) : ∃ χ : Test, χ x = 1 ∧ (∀ y, 0 ≤ (χ y).re ∧ (χ y).im = 0) ∧
      (∀ ψ : Test, tsupport ψ ⊆ tsupport χ → pairing b (testMul φ ψ) = 0) := by
    by_cases hx : x ∈ tsupport φ
    · have hxK : x ∉ support b := fun hk => Set.disjoint_left.mp hdisj hx hk
      obtain ⟨U, hU, hxU, hvan⟩ := (support_local_iff b x).mp hxK
      obtain ⟨χ, hs, hχ, hpos⟩ := exists_test_bump U hU x hxU
      refine ⟨χ, hχ, hpos, fun ψ hψ => hvan _ ?_⟩
      exact (tsupport_mul_subset_right (f := φ) (g := ψ)).trans (hψ.trans hs)
    · obtain ⟨χ, hs, hχ, hpos⟩ := exists_test_bump (tsupport φ)ᶜ isClosed_closure.isOpen_compl x hx
      refine ⟨χ, hχ, hpos, fun ψ hψ => ?_⟩
      have he : testMul φ ψ = testZero := DFunLike.ext _ _ fun y => by
        by_cases hy : y ∈ tsupport φ
        · have hψy : y ∉ tsupport ψ := fun h => (hs (hψ h)) hy
          have hψ0 := image_eq_zero_of_notMem_tsupport hψy
          simp [hψ0]
        · have hφ0 := image_eq_zero_of_notMem_tsupport hy
          simp [hφ0]
      rw [he, pairing_zero]
  choose χ hχ hpos hvan using hloc
  let V : Angle → Set Angle := fun x => {y | 0 < (χ x y).re}
  have hVopen (x : Angle) : IsOpen (V x) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (χ x).cont)
  have hcover : (univ : Set Angle) ⊆ ⋃ x, V x := by
    intro x _
    apply mem_iUnion.mpr
    exact ⟨x, by simp [V,hχ x]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVopen hcover
  let σ := testSum s χ
  have hσr (x : Angle) : 0 < (σ x).re := by
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    change 0 < (∑ j ∈ s, χ j x).re
    rw [Complex.re_sum]
    exact Finset.sum_pos' (fun j _ => (hpos j x).1) ⟨i, hi, hix⟩
  have hσ (x : Angle) : σ x ≠ 0 := by
    intro h
    have hp := hσr x
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  let ρ := fun i => testDiv (χ i) σ hσ
  have hρs (i : Angle) : tsupport (ρ i) ⊆ tsupport (χ i) := by
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [ρ, hzero])
  have hsum : testSum s (fun i => testMul φ (ρ i)) = φ := by
    apply DFunLike.ext
    intro x
    simp only [testSum_apply, testMul_apply, ρ, testDiv_apply]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    change φ x * (σ x / σ x) = φ x
    rw [div_self (hσ x), mul_one]
  rw [← hsum, pairing_sum s _ b C hb]
  exact Finset.sum_eq_zero fun i _ => hvan i _ (hρs i)

/-- The support of a nonzero bounded Fourier-coefficient distribution
cannot be empty. -/
theorem support_nonempty (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (k : ℤ) (hk : b k ≠ 0) : (support b).Nonempty := by
  by_contra h
  have he : support b = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hz := pairing_vanish_disjoint_support b C hb (testMonomial (-k)) (by simp [he])
  exact hk ((pairing_monomial b k).symm.trans hz)

/-- A local smooth cutoff can be inserted in the Fourier functional without
changing the pairing when the removed part lies in an open vanishing set. -/
theorem cutoff_pairing (b : ℤ → ℂ) (C : ℝ) (hb : ∀ k, ‖b k‖ ≤ C)
    (χ φ : Test) (hχ : Disjoint (tsupport χ) (support b)) :
    pairing b (testMul (testSub testOne χ) φ) = pairing b φ := by
  have hm : pairing b (testMul χ φ) = 0 :=
    pairing_vanish_disjoint_support b C hb _ (hχ.mono_left tsupport_mul_subset_left)
  have he : testAdd (testMul (testSub testOne χ) φ) (testMul χ φ) = φ :=
    DFunLike.ext _ _ fun x => by simp; ring
  have ha := pairing_add b C hb (testMul (testSub testOne χ) φ) (testMul χ φ)
  rw [he, hm, add_zero] at ha
  exact ha.symm

end Ransford.Support

#print axioms Ransford.Support.test_summable
#print axioms Ransford.Support.support_closed
#print axioms Ransford.Support.support_local_iff
#print axioms Ransford.Support.pairing_add
#print axioms Ransford.Support.pairing_zero
#print axioms Ransford.Support.pairing_monomial
#print axioms Ransford.Support.fourierOne_injective
#print axioms Ransford.Support.exists_test_bump

#print axioms Ransford.Support.pairing_sum
#print axioms Ransford.Support.pairing_vanish_disjoint_support
#print axioms Ransford.Support.support_nonempty
#print axioms Ransford.Support.cutoff_pairing
