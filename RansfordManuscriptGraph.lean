import RansfordLowerTrace

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators Interval
noncomputable section
namespace Ransford.Manuscript
open Ransford.Trace
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def epigraph (g : ℝ → ℝ) : Set ℂ := {z | g z.re < z.im}
def graphStrip (g : ℝ → ℝ) (n : ℕ) : Set ℂ :=
  {z | |z.re| < (n : ℝ)+1 ∧ g z.re < z.im}

theorem epigraph_open (g : ℝ → ℝ) (hg : Continuous g) : IsOpen (epigraph g) :=
  isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im

theorem graphStrip_open (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) : IsOpen (graphStrip g n) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter (epigraph_open g hg)

theorem graphStrip_preconnected (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) :
    IsPreconnected (graphStrip g n) := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + Complex.I*((g p.1+p.2 : ℝ) : ℂ)
  have hf : Continuous f := by fun_prop
  let S := Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) ×ˢ Ioi (0:ℝ)
  have hS : Convex ℝ S := (convex_Ioo _ _).prod (convex_Ioi _)
  have he : f '' S = graphStrip g n := by
    ext z
    constructor
    · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
      change |(f (x,t)).re| < (n:ℝ)+1 ∧ g (f (x,t)).re < (f (x,t)).im
      simp only [f,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]
      exact ⟨abs_lt.mpr hx,by have : 0 < t := ht; linarith⟩
    · intro hz
      refine ⟨(z.re,z.im-g z.re),⟨abs_lt.mp hz.1,sub_pos.mpr hz.2⟩,?_⟩
      apply Complex.ext <;> simp [f,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [← he]
  exact hS.isPreconnected.image _ hf.continuousOn

/-- Primitive on a graph strip; take a fixed high horizontal segment
and a vertical segment to z. A local rectangular detour proves the
derivative identity, by the Cauchy integral theorem on rectangles. -/
theorem strip_wedge_primitive (g : ℝ → ℝ) (hg : Continuous g) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (epigraph g)) (n : ℕ) (Y : ℝ)
    (hY : ∀ x : ℝ, |x| < (n:ℝ)+1 → g x < Y) :
    ∀ z ∈ graphStrip g n, HasDerivAt (fun w => wedgeIntegral ((Y : ℂ)*Complex.I) w H) (H z) z := by
  intro z hz
  let c : ℂ := (Y : ℂ)*Complex.I
  have hcr : c.re = 0 := by simp [c,Complex.mul_re]
  have hci : c.im = Y := by simp [c,Complex.mul_im]
  have hOz : z ∈ epigraph g := hz.2
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (graphStrip_open g hg n) z hz
  have hsubE : ball z r ⊆ epigraph g := fun w hw => (hsub hw).2
  have hball := hH.mono hsubE
  have hder := hball.isConservativeOn.hasDerivAt_wedgeIntegral hball.continuousOn (mem_ball_self hr)
  have hder' : HasDerivAt (fun w => wedgeIntegral z w H + wedgeIntegral c z H) (H z) z := hder.add_const _
  apply hder'.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hwS := hsub hw
  have hsmall (x : ℝ) (hx : x ∈ uIcc z.re w.re) : |x| < (n:ℝ)+1 ∧ g x < z.im := by
    have hxD : |x-z.re| ≤ |w.re-z.re| := by
      rcases mem_uIcc.mp hx with hx | hx
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr (hx.1.trans hx.2))]
        linarith [hx.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr (hx.1.trans hx.2))]
        linarith [hx.1]
    have hpoint : (x : ℂ)+(z.im : ℂ)*Complex.I ∈ ball z r := by
      rw [mem_ball,Complex.dist_eq_re_im]
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_add,add_zero,sub_self,zero_pow,
        OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,Real.sqrt_sq_eq_abs]
      rw [mem_ball,dist_eq_norm] at hw
      norm_num [Real.sqrt_sq_eq_abs]
      exact hxD.trans_lt ((Complex.abs_re_le_norm (w-z)).trans_lt hw)
    simpa [graphStrip,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using hsub hpoint
  have hHor (a b : ℝ) (ha : |a| < (n:ℝ)+1) (hb : |b| < (n:ℝ)+1) :
      IntervalIntegrable (fun x : ℝ => H ((x : ℂ)+(Y : ℂ)*Complex.I)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply hH.continuousOn.comp (by fun_prop)
    intro t ht
    have ht' : t ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) :=
      by
        rcases mem_uIcc.mp ht with ht | ht <;> exact ⟨by linarith [(abs_lt.mp ha).1,(abs_lt.mp hb).1,ht.1],by linarith [(abs_lt.mp ha).2,(abs_lt.mp hb).2,ht.2]⟩
    simpa [epigraph,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using hY t (abs_lt.mpr ht')
  have hVert (x s t : ℝ) (hs : g x < s) (ht : g x < t) :
      IntervalIntegrable (fun y : ℝ => H ((x : ℂ)+(y : ℂ)*Complex.I)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    apply hH.continuousOn.comp (by fun_prop)
    intro y hy
    have hy' : y ∈ Ioi (g x) := by
      rcases mem_uIcc.mp hy with hy | hy
      · exact hs.trans_le hy.1
      · exact ht.trans_le hy.1
    simpa [epigraph,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using hy'
  have hI₁ := intervalIntegral.integral_add_adjacent_intervals
    (hHor 0 z.re (by simp; positivity) hz.1) (hHor z.re w.re hz.1 hwS.1)
  have hI₂ := intervalIntegral.integral_add_adjacent_intervals
    (hVert w.re Y z.im (hY _ hwS.1) (hsmall _ right_mem_uIcc).2)
    (hVert w.re z.im w.im (hsmall _ right_mem_uIcc).2 hwS.2)
  have hrect : Rectangle ((z.re : ℂ)+(Y : ℂ)*Complex.I)
      ((w.re : ℂ)+(z.im : ℂ)*Complex.I) ⊆ epigraph g := by
    intro q hq
    rw [Rectangle,mem_reProdIm] at hq
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_add,add_zero] at hq
    have hh := hsmall q.re hq.1
    exact (lt_min (hY _ hh.1) hh.2).trans_le hq.2.1
  have hrectzero := hH.isConservativeOn _ _ hrect
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq] at hrectzero
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_add,add_zero] at hrectzero
  change wedgeIntegral c w H = wedgeIntegral z w H + wedgeIntegral c z H
  simp only [wedgeIntegral,hcr,hci]
  rw [← hI₁,← hI₂]
  simp only [smul_eq_mul,mul_add] at hrectzero ⊢
  linear_combination hrectzero

theorem graphStrip_mono (g : ℝ → ℝ) : Monotone (graphStrip g) := by
  intro n m hnm z hz
  exact ⟨hz.1.trans_le (by gcongr),hz.2⟩

theorem graphStrip_exhausts (g : ℝ → ℝ) (z : ℂ) (hz : z ∈ epigraph g) :
    ∃ n, z ∈ graphStrip g n := by
  obtain ⟨n,hn⟩ := exists_nat_gt |z.re|
  exact ⟨n,hn.trans (by linarith),hz⟩

def graphBase (g : ℝ → ℝ) : ℂ := ((g 0+1 : ℝ) : ℂ)*Complex.I

theorem graphBase_mem (g : ℝ → ℝ) (n : ℕ) : graphBase g ∈ graphStrip g n := by
  simp [graphBase,graphStrip,Complex.mul_re,Complex.mul_im]
  positivity

/-- Existence of the normalized primitive on the entire Lipschitz
epigraph, not merely on the half-plane used in the application. -/
theorem graph_primitive (g : ℝ → ℝ) (hg : Continuous g) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (epigraph g)) :
    ∃ Q : ℂ → ℂ, Q (graphBase g) = 0 ∧ ∀ z ∈ epigraph g, HasDerivAt Q (H z) z := by
  classical
  have hY (n : ℕ) : ∃ Y : ℝ, ∀ x : ℝ, |x| < (n:ℝ)+1 → g x < Y := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-((n:ℝ)+1)) ((n:ℝ)+1))).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨B+1,fun x hx => ?_⟩
    have hx' : x ∈ Icc (-((n:ℝ)+1)) ((n:ℝ)+1) := ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩
    have hh := hB x hx'
    rw [Real.norm_eq_abs] at hh
    linarith [le_abs_self (g x)]
  choose Y hY using hY
  let P := fun n z => wedgeIntegral ((Y n : ℂ)*Complex.I) z H
  let Q := fun n z => P n z - P n (graphBase g)
  have hQ₀ (n : ℕ) : Q n (graphBase g) = 0 := by simp [Q]
  have hQ (n : ℕ) (z : ℂ) (hz : z ∈ graphStrip g n) : HasDerivAt (Q n) (H z) z :=
    (strip_wedge_primitive g hg H hH n (Y n) (hY n) z hz).sub_const _
  have hagree (n m : ℕ) (hnm : n ≤ m) : EqOn (Q n) (Q m) (graphStrip g n) := by
    have h₁ : DifferentiableOn ℂ (Q n) (graphStrip g n) :=
      fun z hz => (hQ n z hz).differentiableAt.differentiableWithinAt
    have h₂ : DifferentiableOn ℂ (Q m) (graphStrip g n) :=
      fun z hz => (hQ m z (graphStrip_mono g hnm hz)).differentiableAt.differentiableWithinAt
    apply (graphStrip_open g hg n).eqOn_of_deriv_eq (graphStrip_preconnected g hg n) h₁ h₂ ?_ (graphBase_mem g n)
    · rw [hQ₀ n,hQ₀ m]
    · intro z hz
      rw [(hQ n z hz).deriv,(hQ m z (graphStrip_mono g hnm hz)).deriv]
  let N : ℂ → ℕ := fun z => if hz : z ∈ epigraph g then (graphStrip_exhausts g z hz).choose else 0
  have hN (z : ℂ) (hz : z ∈ epigraph g) : z ∈ graphStrip g (N z) := by
    simpa only [N,dite_eq_left hz] using (graphStrip_exhausts g z hz).choose_spec
  let R : ℂ → ℂ := fun z => Q (N z) z
  have hR (n : ℕ) : EqOn R (Q n) (graphStrip g n) := by
    intro z hz
    have hzN := hN z hz.2
    dsimp [R]
    rcases le_total (N z) n with hn | hn
    · exact hagree _ _ hn hzN
    · exact (hagree _ _ hn hz).symm
  refine ⟨R,(hR 0 (graphBase_mem g 0)).trans (hQ₀ 0),?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := graphStrip_exhausts g z hz
  apply (hQ n z hn).congr_of_eventuallyEq
  exact (hR n).eventuallyEq_of_mem ((graphStrip_open g hg n).mem_nhds hn)

/-- Uniform convergence of the normalized primitives on each compact
offset graph arc. The paths lie in a compact part of the epigraph. -/
theorem graph_primitive_convergence (g : ℝ → ℝ) (hg : Continuous g)
    (Q H : ℕ → ℂ → ℂ) (P G : ℂ → ℂ)
    (hQ : ∀ j z, z ∈ epigraph g → HasDerivAt (Q j) (H j z) z)
    (hP : ∀ z, z ∈ epigraph g → HasDerivAt P (G z) z)
    (hQ₀ : ∀ j, Q j (graphBase g) = 0) (hP₀ : P (graphBase g) = 0)
    (hconv : TendstoLocallyUniformlyOn H G atTop (epigraph g)) :
    ∀ t > 0, ∀ a b ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ uIcc a b, ‖Q j (graph g t x)-P (graph g t x)‖ ≤ ε := by
  intro t ht a b ε hε
  let B := max |a| |b|+1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn hg.continuousOn
  let M := max A 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgb (x : ℝ) (hx : |x| ≤ B) : |g x| ≤ M := by
    have h := hA x (abs_le.mp hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let δ := min t 1
  have hδ : 0 < δ := lt_min ht zero_lt_one
  let Y := M+t+2
  have hY : 0 < Y := by dsimp [Y]; linarith
  let R := B+M+Y+1
  have hR : 0 < R := by dsimp [R]; positivity
  let S : Set ℂ := {z | |z.re| ≤ B ∧ g z.re + δ ≤ z.im ∧ z.im ≤ Y}
  have hSclosed : IsClosed S := (isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le ((hg.comp Complex.continuous_re).add continuous_const) Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))
  have hSbound : S ⊆ closedBall 0 R := by
    intro z hz
    have hgz := hgb z.re hz.1
    have him : |z.im| ≤ M+Y := abs_le.mpr ⟨by linarith [hz.2.1,(abs_le.mp hgz).1],by linarith [hz.2.2]⟩
    apply mem_closedBall_zero_iff.mpr
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by dsimp [R]; linarith [hz.1])
  have hS : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset hSclosed hSbound
  have hSE : S ⊆ epigraph g := fun z hz => by have hh := hz.2.1; change g z.re < z.im; linarith
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact (epigraph_open g hg)).mp hconv S hSE hS
  have hden : 0 < 6*R+1 := by positivity
  let κ := ε/(6*R+1)
  have hκ : 0 < κ := div_pos hε hden
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif κ hκ] with j hj x hx
  have hxB : |x| ≤ B := by
    have h1 : |a| ≤ B := by dsimp [B]; linarith [le_max_left |a| |b|]
    have h2 : |b| ≤ B := by dsimp [B]; linarith [le_max_right |a| |b|]
    apply abs_le.mpr
    rcases mem_uIcc.mp hx with hx | hx <;> constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,hx.1,hx.2]
  let z₀ := graphBase g
  let z₁ : ℂ := (Y : ℂ)*Complex.I
  let z₂ : ℂ := (x : ℂ)+(Y : ℂ)*Complex.I
  let z₃ := graph g t x
  have hYmax (u : ℝ) (hu : |u| ≤ B) : g u + δ ≤ Y := by
    have hu' := hgb u hu
    dsimp [Y,δ]
    linarith [le_abs_self (g u),min_le_left t (1:ℝ)]
  have h0B : |(0 : ℝ)| ≤ B := by simpa using hB.le
  have h0g := hgb 0 h0B
  have hxg := hgb x hxB
  have h₀ : z₀ ∈ S := by
    change _ ∧ _ ∧ _
    simp only [z₀,graphBase,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_add,add_zero]
    exact ⟨h0B,by dsimp [δ]; linarith [min_le_right t (1:ℝ)],by dsimp [Y]; linarith [le_abs_self (g 0)]⟩
  have h₁ : z₁ ∈ S := by
    change _ ∧ _ ∧ _
    simp [z₁,Complex.mul_re,Complex.mul_im,hB.le,hYmax 0 h0B]
  have h₂ : z₂ ∈ S := by
    change _ ∧ _ ∧ _
    simp [z₂,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,hxB,hYmax x hxB]
  have h₃ : z₃ ∈ S := by
    change _ ∧ _ ∧ _
    simp only [z₃,graph,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,one_mul,mul_one,zero_add,add_zero]
    exact ⟨hxB,by dsimp [δ]; linarith [min_le_left t (1:ℝ)],by dsimp [Y]; linarith [le_abs_self (g x)]⟩
  have hconvbound (K : Set ℂ) (hK : Convex ℝ K) (hKS : K ⊆ S)
      (u v : ℂ) (hu : u ∈ K) (hv : v ∈ K) :
      ‖(Q j v-P v)-(Q j u-P u)‖ ≤ κ*(2*R) := by
    have hd (w : ℂ) (hw : w ∈ K) := (hQ j w (hSE (hKS hw))).sub (hP w (hSE (hKS hw)))
    have hder (w : ℂ) (hw : w ∈ K) :
        ‖fderiv ℂ (fun z => Q j z-P z) w‖ ≤ κ := by
      rw [← norm_deriv_eq_norm_fderiv]
      change ‖deriv (Q j-P) w‖ ≤ κ
      rw [(hd w hw).deriv]
      have h := hj w (hKS hw)
      rw [dist_eq_norm,norm_sub_rev] at h
      exact h.le
    have he := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hd w hw).differentiableAt) hder hK hu hv
    have hb : ‖v-u‖ ≤ 2*R := (norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.mp (hSbound (hKS hu)),mem_closedBall_zero_iff.mp (hSbound (hKS hv))])
    exact he.trans (mul_le_mul_of_nonneg_left hb hκ.le)
  let vert (u : ℝ) : Set ℂ := {z | z.re ≤ u} ∩ {z | u ≤ z.re} ∩
    {z | g u + δ ≤ z.im} ∩ {z | z.im ≤ Y}
  have hvConv (u : ℝ) : Convex ℝ (vert u) :=
    (((convex_halfSpace_re_le u).inter (convex_halfSpace_re_ge u)).inter
      (convex_halfSpace_im_ge (g u+δ))).inter (convex_halfSpace_im_le Y)
  have hvSub (u : ℝ) (hu : |u| ≤ B) : vert u ⊆ S := by
    intro z hz
    have he : z.re = u := le_antisymm hz.1.1.1 hz.1.1.2
    exact ⟨he.symm ▸ hu,by rw [he]; exact hz.1.2,hz.2⟩
  let horiz : Set ℂ := {z | z.re ≤ B} ∩ {z | -B ≤ z.re} ∩ {z | Y ≤ z.im} ∩ {z | z.im ≤ Y}
  have hhConv : Convex ℝ horiz :=
    (((convex_halfSpace_re_le B).inter (convex_halfSpace_re_ge (-B))).inter
      (convex_halfSpace_im_ge Y)).inter (convex_halfSpace_im_le Y)
  have hhSub : horiz ⊆ S := by
    intro z hz
    have hzr : |z.re| ≤ B := abs_le.mpr ⟨hz.1.1.2,hz.1.1.1⟩
    exact ⟨hzr,(hYmax z.re hzr).trans hz.1.2,hz.2⟩
  have h₀v : z₀ ∈ vert 0 := by
    have hr : z₀.re = 0 := by simp [z₀,graphBase,Complex.mul_re]
    exact ⟨⟨⟨hr.le,hr.ge⟩,by simpa [hr] using h₀.2.1⟩,h₀.2.2⟩
  have h₁v : z₁ ∈ vert 0 := by
    have hr : z₁.re = 0 := by simp [z₁,Complex.mul_re]
    exact ⟨⟨⟨hr.le,hr.ge⟩,by simpa [hr] using h₁.2.1⟩,h₁.2.2⟩
  have h₂v : z₂ ∈ vert x := by
    have hr : z₂.re = x := by simp [z₂,Complex.add_re,Complex.mul_re]
    exact ⟨⟨⟨hr.le,hr.ge⟩,by simpa [hr] using h₂.2.1⟩,h₂.2.2⟩
  have h₃v : z₃ ∈ vert x := by
    have hr : z₃.re = x := by simp [z₃,graph,Complex.add_re,Complex.mul_re]
    exact ⟨⟨⟨hr.le,hr.ge⟩,by simpa [hr] using h₃.2.1⟩,h₃.2.2⟩
  have h₁h : z₁ ∈ horiz :=
    ⟨⟨⟨(abs_le.mp h₁.1).2,(abs_le.mp h₁.1).1⟩,by simp [z₁,Complex.mul_im]⟩,h₁.2.2⟩
  have h₂h : z₂ ∈ horiz :=
    ⟨⟨⟨(abs_le.mp h₂.1).2,(abs_le.mp h₂.1).1⟩,by simp [z₂,Complex.add_im,Complex.mul_im]⟩,h₂.2.2⟩
  have hfirst := hconvbound (vert 0) (hvConv 0) (hvSub 0 h0B) z₀ z₁ h₀v h₁v
  have hsecond := hconvbound horiz hhConv hhSub z₁ z₂ h₁h h₂h
  have hthird := hconvbound (vert x) (hvConv x) (hvSub x hxB) z₂ z₃ h₂v h₃v
  have hsum : Q j z₃-P z₃ = ((Q j z₃-P z₃)-(Q j z₂-P z₂)) +
      ((Q j z₂-P z₂)-(Q j z₁-P z₁)) + ((Q j z₁-P z₁)-(Q j z₀-P z₀)) := by
    rw [show Q j z₀ = 0 from hQ₀ j,show P z₀ = 0 from hP₀]
    ring
  change ‖Q j z₃-P z₃‖ ≤ ε
  rw [hsum]
  have hh := norm_add_le (((Q j z₃-P z₃)-(Q j z₂-P z₂)) + ((Q j z₂-P z₂)-(Q j z₁-P z₁))) ((Q j z₁-P z₁)-(Q j z₀-P z₀))
  have hh' := norm_add_le ((Q j z₃-P z₃)-(Q j z₂-P z₂)) ((Q j z₂-P z₂)-(Q j z₁-P z₁))
  have hκeq : κ*(6*R+1) = ε := div_mul_cancel₀ _ hden.ne'
  nlinarith

end Ransford.Manuscript
#print axioms Ransford.Manuscript.graphStrip_preconnected
#print axioms Ransford.Manuscript.strip_wedge_primitive

#print axioms Ransford.Manuscript.graph_primitive

#print axioms Ransford.Manuscript.graph_primitive_convergence
