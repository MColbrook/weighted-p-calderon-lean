module
public import SmoothNormalChartLevelBoundary
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-! A genuine lower-side smooth defining function, obtained by reflecting the
actual product normal coordinate and reusing the checked upper-side inverse-germ
theorem. No new inverse-derivative argument or nonzero-gradient certificate is
assumed. Codex AI; accepted normal-chart calculus and
pinned Mathlib product/negation homeomorphisms reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_defining_function_of_smooth_normal_chart_lower
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph (E × ℝ) Y)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (U Ω : Set Y) (hU : IsOpen U) (hUt : U⊆e.target)
    (x : Y) (hx : x∈U) (a : ℝ) (ha : (e.symm x).2=a)
    (hChar : ∀ y∈U,(y∈Ω ↔ (e.symm y).2<a)) :
    ∃ ρ : Y → ℝ,ContDiffOn ℝ ∞ ρ U ∧ ρ x=0 ∧
      fderivWithin ℝ ρ U x≠0 ∧ U∩Ω=U∩{y | ρ y<0} := by
  let R : (E × ℝ) ≃ₜ (E × ℝ) :=
    (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
  let e' : OpenPartialHomeomorph (E × ℝ) Y := R.toOpenPartialHomeomorph.trans e
  have hR : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (fun q : E × ℝ => (q.1,-q.2))
    exact contDiff_fst.prodMk contDiff_snd.neg
  have hRi : ContDiff ℝ ∞ R.symm := by
    change ContDiff ℝ ∞ (fun q : E × ℝ => (q.1,-q.2))
    exact contDiff_fst.prodMk contDiff_snd.neg
  have he' : ContDiff ℝ ∞ e' := by
    change ContDiff ℝ ∞ (e ∘ R)
    exact he.comp hR
  have ht : e'.target⊆e.target := by
    intro y hy
    exact hy.1
  have hi' : ContDiffOn ℝ ∞ e'.symm e'.target := by
    change ContDiffOn ℝ ∞ (R.symm ∘ e.symm) e'.target
    exact hRi.contDiffOn.comp (hi.mono ht) (fun _ _ => mem_univ _)
  have hUt' : U⊆e'.target := by
    intro y hy
    exact ⟨hUt hy,mem_univ _⟩
  have ha' : (e'.symm x).2= -a := by
    change -(e.symm x).2= -a
    rw [ha]
  apply exists_defining_function_of_smooth_normal_chart e' he' hi' U Ω hU hUt' x hx (-a) ha'
  intro y hy
  change (y∈Ω ↔ -a< -(e.symm y).2)
  simpa only [neg_lt_neg_iff] using hChar y hy

end WeightedCalderon.GreenSource
