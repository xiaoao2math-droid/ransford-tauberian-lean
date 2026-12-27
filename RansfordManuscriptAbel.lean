import RansfordManuscriptMain

open Set Filter Complex MeasureTheory Metric Topology
open scoped Topology BigOperators
noncomputable section
namespace Ransford.Manuscript
open Ransford.Support Ransford.Wiener Ransford.Analytic Ransford.Shift
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def angleLift (L : Set Ransford.Support.Angle) : Set ℝ :=
  (fun x : ℝ => (x : Ransford.Support.Angle)) ⁻¹' L

theorem angleLift_periodic (L : Set Ransford.Support.Angle) (x : ℝ) :
    x+2*Real.pi ∈ angleLift L ↔ x ∈ angleLift L := by
  simp [angleLift]

theorem angleDist_periodic (L : Set Ransford.Support.Angle) (hL : IsClosed L) (hne : L.Nonempty) :
    Function.Periodic (fun x => infDist x (angleLift L)) (2*Real.pi) := by
  have hA : IsClosed (angleLift L) := hL.preimage (AddCircle.continuous_mk' _)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective x
  have hAne : (angleLift L).Nonempty := ⟨y,by change (y : Ransford.Support.Angle) ∈ L; rwa [hy]⟩
  intro t
  obtain ⟨u,hu,hud⟩ := hA.exists_infDist_eq_dist hAne t
  obtain ⟨v,hv,hvd⟩ := hA.exists_infDist_eq_dist hAne (t+2*Real.pi)
  have hu' := (angleLift_periodic L u).mpr hu
  have hv' : v-2*Real.pi ∈ angleLift L := by
    apply (angleLift_periodic L (v-2*Real.pi)).mp
    simpa using hv
  change infDist (t+2*Real.pi) (angleLift L) = infDist t (angleLift L)
  apply le_antisymm
  · rw [hud]
    calc
      _ ≤ dist (t+2*Real.pi) (u+2*Real.pi) := infDist_le_dist_of_mem hu'
      _ = _ := dist_add_right _ _ _
  · rw [hvd]
    calc
      _ ≤ dist t (v-2*Real.pi) := infDist_le_dist_of_mem hv'
      _ = _ := by rw [Real.dist_eq,Real.dist_eq]; congr 1; ring

/-- Exact Lemma 2.2, in the original periodic angular lift of L. -/
theorem lemma_2_2 (a : ℕ → ℂ) (L : Set Ransford.Support.Angle) (hL : IsClosed L)
    (hne : L.Nonempty) (M : ℝ) (hM : 0 ≤ M)
    (hpartial : ∀ x ∈ L, ∀ n, ‖Ransford.partialSum a n (ζ x)‖ ≤ M) :
    LipschitzWith 1 (fun x => infDist x (angleLift L)) ∧
    Function.Periodic (fun x => infDist x (angleLift L)) (2*Real.pi) ∧
    (∀ n x t, 0 < t →
      max ‖F a n (radial t x)‖ ‖P a n (radial (-t) x)‖ ≤
        2*M*(1+infDist x (angleLift L)/(Real.exp t-1))) ∧
    (∀ n z, infDist z.re (angleLift L) < z.im → ‖F a n (angleExp z)‖ ≤ 4*M) ∧
    (∀ n z, z.im < -infDist z.re (angleLift L) → ‖P a n (angleExp z)‖ ≤ 4*M) := by
  have hA : IsClosed (angleLift L) := hL.preimage (AddCircle.continuous_mk' _)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective x
  have hAne : (angleLift L).Nonempty := ⟨y,by change (y : Ransford.Support.Angle) ∈ L; rwa [hy]⟩
  have hA_bound (u : ℝ) (hu : u ∈ angleLift L) (n : ℕ) :
      ‖Ransford.partialSum a n (Complex.exp (Complex.I*(u : ℂ)))‖ ≤ M := by
    rw [← circle_char_exp]
    exact hpartial _ hu n
  exact ⟨lipschitz_infDist_pt (angleLift L),angleDist_periodic L hL ⟨x,hx⟩,
    actual_abel a (angleLift L) hA hAne M hA_bound,
    upper_graph_abel_bound a (angleLift L) hA hAne M hM hA_bound,
    lower_graph_abel_bound a (angleLift L) hA hAne M hM hA_bound⟩

end Ransford.Manuscript
#print axioms Ransford.Manuscript.angleDist_periodic
#print axioms Ransford.Manuscript.lemma_2_2
