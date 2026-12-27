import RansfordManuscriptCauchyTransform
import RansfordRemarks

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

/-- Lemma 3.1 of the supplied TeX, with the actual closed L in K and
its full periodic real lift. The relative interior is taken on K itself. -/
theorem lemma_3_1 (a : ℕ → ℂ) (b : ℤ → ℂ) (C M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (L : Set Ransford.Support.Angle) (hL : IsClosed L) (hLK : L ⊆ support b)
    (hpartial : ∀ u ∈ L, ∀ n, ‖Ransford.partialSum a n (ζ u)‖ ≤ M) :
    interior {u : support b | (u : Ransford.Support.Angle) ∈ L} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x₀ hx₀
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp (isOpen_interior :
    IsOpen (interior {u : support b | (u : Ransford.Support.Angle) ∈ L}))
  have hxV : (x₀ : Ransford.Support.Angle) ∈ V := by
    change x₀ ∈ Subtype.val ⁻¹' V
    rwa [hVe]
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (x₀ : Ransford.Support.Angle)
  let A := (fun x : ℝ => (x : Ransford.Support.Angle)) ⁻¹' L
  let U := (fun x : ℝ => (x : Ransford.Support.Angle)) ⁻¹' V
  have hc : Continuous (fun x : ℝ => (x : Ransford.Support.Angle)) := AddCircle.continuous_mk' _
  have hA : IsClosed A := hL.preimage hc
  have hyU : y ∈ U := by change (y : Ransford.Support.Angle) ∈ V; rwa [hy]
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (hV.preimage hc) y hyU
  let h := min (r/4) (Real.pi/4)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhπ : h < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hrh : 2*h < r := by
    have := min_le_left (r/4) (Real.pi/4)
    dsimp [h]
    linarith
  have hyA : y ∈ A := by
    change (y : Ransford.Support.Angle) ∈ L
    rw [hy]
    have hmem : x₀ ∈ {u : support b | (u : Ransford.Support.Angle) ∈ L} := interior_subset hx₀
    exact hmem
  have hlocal (t : ℝ) (ht : t ∈ Ioo (y-2*h) (y+2*h)) :
      (t : Ransford.Support.Angle) ∈ support b ↔ t ∈ A := by
    constructor
    · intro htK
      have htball : t ∈ ball y r := by
        rw [mem_ball,Real.dist_eq]
        have hle : |t-y| ≤ 2*h := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
        exact hle.trans_lt hrh
      have htV : (t : Ransford.Support.Angle) ∈ V := hsub htball
      let t' : support b := ⟨(t : Ransford.Support.Angle),htK⟩
      have he : t' ∈ interior {u : support b | (u : Ransford.Support.Angle) ∈ L} := by
        rw [← hVe]
        exact htV
      have hmem : t' ∈ {u : support b | (u : Ransford.Support.Angle) ∈ L} := interior_subset he
      exact hmem
    · exact fun htA => hLK htA
  have hbound (u : ℝ) (hu : u ∈ A) (n : ℕ) :
      ‖Ransford.partialSum a n (Complex.exp (Complex.I*(u : ℂ)))‖ ≤ M := by
    rw [← circle_char_exp]
    exact hpartial _ hu n
  have hcontr := eliminate_support_neighborhood a b C M hM ha hb ns hns hlim A hA hbound
    y h hh hhπ hyA hlocal (cauchyTransform b ∘ angleExp) (cauchy_angle_hol b C hb) (cauchy_angle_up b) (cauchy_angle_down b)
  rw [hy] at hcontr
  exact hcontr x₀.2

/-- Exact Baire-level sets on the compact circular support K. -/
theorem level_interior_empty (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k)))
    (m : ℕ) :
    interior {x : support b | ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ (m : ℝ)} = ∅ := by
  let L : Set Ransford.Support.Angle := support b ∩ {u | ∀ n, ‖Ransford.partialSum a n (ζ u)‖ ≤ (m : ℝ)}
  have hcont (n : ℕ) : Continuous (fun u : Ransford.Support.Angle => Ransford.partialSum a n (ζ u)) := by
    unfold Ransford.partialSum
    have hζ : Continuous ζ := unitChar.cont
    fun_prop
  have hL : IsClosed L := by
    apply (support_closed b).inter
    rw [show {u : Ransford.Support.Angle | ∀ n, ‖Ransford.partialSum a n (ζ u)‖ ≤ (m : ℝ)} =
      ⋂ n : ℕ, {u | ‖Ransford.partialSum a n (ζ u)‖ ≤ (m : ℝ)} by ext u; simp]
    exact isClosed_iInter fun n => isClosed_le (hcont n).norm continuous_const
  have h := lemma_3_1 a b C m (by positivity) ha hb ns hns hlim L hL inter_subset_left
    (fun u hu => hu.2)
  convert h using 2
  ext x
  simp [L]

/-- Theorem 1.1, with precisely the proof's empty-E / nonempty-E split:
Cauchy estimates; or bounded coefficients, nonzero right limit, support
contained in E, and Baire contradiction on the compact circular support. -/
theorem theorem_1_1 (a : ℕ → ℂ) (E : Set Ransford.Support.Angle) (_hE : IsClosed E)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M)
    (hregular : ∀ x ∉ E, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
        DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z)) :
    Tendsto a atTop (𝓝 0) := by
  by_cases hE0 : E = ∅
  · exact coefficient_decay_cauchy a hs (fun x => hregular x (by simp [hE0]))
  · obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp hE0
    obtain ⟨M,hM⟩ := hbounded x hx
    let C := 2*M
    have ha : ∀ k, ‖a k‖ ≤ C := Ransford.coefficient_bound a _ (char_norm x) M hM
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
    have hKne := support_nonempty b C hb 0 hb₀
    have hKE : support b ⊆ E := (lemma_2_1 a b C ha hb ns hnt hlim E hregular).1
    let K := support b
    let : Nonempty K := hKne.to_subtype
    let : CompleteSpace K := (support_closed b).isComplete.completeSpace_coe
    let f := fun n (u : K) => Ransford.partialSum a n (ζ u)
    have hfc (n : ℕ) : Continuous (f n) := by
      unfold f Ransford.partialSum
      have hζ : Continuous (fun u : K => ζ u) := unitChar.cont.comp continuous_subtypeVal
      fun_prop
    exact Ransford.baire_contradiction f hfc (fun u => hbounded u (hKE u.2))
      (level_interior_empty a b C ha hb ns hnt hlim)

/-- Corollary 1.2 with the ORIGINAL Theorem 1.1 entry point. -/
theorem corollary_1_2_original (a : ℕ → ℂ) (E : Set Ransford.Support.Angle) (hE : IsClosed E)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M)
    (hregular : ∀ x ∉ E, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
        DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (I : Set Ransford.Support.Angle) (hI : IsCompact I) (hIE : I ⊆ Eᶜ) :
    TendstoUniformlyOn (fun N x => Ransford.partialSum a (N+1) (ζ x))
      (circleBoundary a) atTop I :=
  fatou_riesz_fourier_cutoff a (theorem_1_1 a E hE hs hbounded hregular) E hE hregular I hI hIE

/-- Remark 4.3, as stated on K itself rather than the real lift. -/
theorem remark_4_3 (a : ℕ → ℂ) (b : ℤ → ℂ) (C : ℝ)
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) (ns : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ k : ℤ, Tendsto (fun j => extendCoeffs a ((ns j : ℤ)+k)) atTop (𝓝 (b k))) :
    Dense {x : support b | ¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M} ∧
    IsGδ {x : support b | ¬ ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M} := by
  let K := support b
  let : CompleteSpace K := (support_closed b).isComplete.completeSpace_coe
  let f := fun n (x : K) => Ransford.partialSum a n (ζ x)
  let U := fun m : ℕ => {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ
  have hfc (n : ℕ) : Continuous (f n) := by
    unfold f Ransford.partialSum
    have hζ : Continuous (fun x : K => ζ x) := unitChar.cont.comp continuous_subtypeVal
    fun_prop
  have hopen (m : ℕ) : IsOpen (U m) := by
    change IsOpen ({x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ)
    rw [isOpen_compl_iff]
    rw [show {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)} = ⋂ n : ℕ, {x : K | ‖f n x‖ ≤ (m : ℝ)} by ext x; simp]
    exact isClosed_iInter fun n => isClosed_le (hfc n).norm continuous_const
  have hdense (m : ℕ) : Dense (U m) := by
    rw [show U m = {x : K | ∀ n, ‖f n x‖ ≤ (m : ℝ)}ᶜ by rfl, ← interior_eq_empty_iff_dense_compl]
    exact level_interior_empty a b C ha hb ns hns hlim m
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

/-- The pointwise original corollary converges to the actual value of
the holomorphic continuation, not just an abstract boundary limit. -/
theorem corollary_1_2_pointwise (a : ℕ → ℂ) (E : Set Ransford.Support.Angle) (hE : IsClosed E)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ => ‖a k‖ * r^k))
    (hbounded : ∀ x ∈ E, ∃ M : ℝ, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M)
    (hregular : ∀ x ∉ E, ∃ W : Set ℂ, ∃ H : ℂ → ℂ, IsOpen W ∧ ζ x ∈ W ∧
        DifferentiableOn ℂ H W ∧ (∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z))
    (x : Ransford.Support.Angle) (hx : x ∉ E)
    (W : Set ℂ) (H : ℂ → ℂ) (hW : IsOpen W) (hxW : ζ x ∈ W)
    (hH : DifferentiableOn ℂ H W) (hagree : ∀ z ∈ W, ‖z‖ < 1 → H z = F a 0 z) :
    Tendsto (fun N => Ransford.partialSum a (N+1) (ζ x)) atTop (𝓝 (H (ζ x))) := by
  rw [← circleBoundary_eq a x W H hW hxW hH.continuousOn hagree]
  exact (corollary_1_2_original a E hE hs hbounded hregular {x} isCompact_singleton
    (by simpa using hx)).tendsto_at (mem_singleton x)

end Ransford.Manuscript
#print axioms Ransford.Manuscript.lemma_3_1
#print axioms Ransford.Manuscript.level_interior_empty
#print axioms Ransford.Manuscript.theorem_1_1
#print axioms Ransford.Manuscript.corollary_1_2_original

#print axioms Ransford.Manuscript.remark_4_3

#print axioms Ransford.Manuscript.corollary_1_2_pointwise
