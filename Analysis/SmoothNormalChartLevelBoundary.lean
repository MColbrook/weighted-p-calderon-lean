module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Tactic

/-! A real smooth local defining function from an actual normal chart.
Its differential is proved nonzero from the true inverse germ and the chain
rule. Smoothness and a nonzero differential are conclusions, not caller
certificates. Codex AI; attributed inverse-germ method
of LocalDiffeomorphDerivative and pinned Mathlib calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_defining_function_of_smooth_normal_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph (E × ℝ) Y)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (U Ω : Set Y) (hU : IsOpen U) (hUt : U⊆e.target)
    (x : Y) (hx : x∈U) (a : ℝ) (ha : (e.symm x).2=a)
    (hChar : ∀ y∈U,(y∈Ω ↔ a<(e.symm y).2)) :
    ∃ ρ : Y → ℝ,ContDiffOn ℝ ∞ ρ U ∧ ρ x=0 ∧
      fderivWithin ℝ ρ U x≠0 ∧ U∩Ω=U∩{y | ρ y<0} := by
  let ρ : Y → ℝ := fun y => a-(e.symm y).2
  have hρ : ContDiffOn ℝ ∞ ρ U :=
    contDiffOn_const.sub (contDiff_snd.contDiffOn.comp (hi.mono hUt)
      (fun _ _ => mem_univ _))
  have hρd : DifferentiableAt ℝ ρ x :=
    (hρ.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  let z : E × ℝ := e.symm x
  have hz : z∈e.source := e.symm.map_source (hUt hx)
  have hEx : e z=x := e.right_inv (hUt hx)
  have hGerm : (ρ ∘ e) =ᶠ[𝓝 z] (fun q : E × ℝ => a-q.2) := by
    filter_upwards [e.open_source.mem_nhds hz] with q hq
    change a-(e.symm (e q)).2=a-q.2
    rw [e.left_inv hq]
  have hρat : DifferentiableAt ℝ ρ (e z) := by
    simpa only [hEx] using hρd
  have hD := hρat.hasFDerivAt.comp z ((he.differentiable (by simp) z).hasFDerivAt)
  rw [hEx] at hD
  have hDirect : HasFDerivAt (fun q : E × ℝ => a-q.2)
      (-(ContinuousLinearMap.snd ℝ E ℝ)) z := by
    exact ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt).const_sub a
  have hDerivative := (hD.congr_of_eventuallyEq hGerm.symm).unique hDirect
  refine ⟨ρ,hρ,by change a-(e.symm x).2=0; rw [ha,sub_self],?_,?_⟩
  · intro hzero
    rw [fderivWithin_of_isOpen hU hx] at hzero
    rw [hzero] at hDerivative
    have hval := congrArg (fun L : (E × ℝ) →L[ℝ] ℝ => L (0,1)) hDerivative
    norm_num at hval
  · ext y
    constructor
    · rintro ⟨hy,hΩ⟩
      exact ⟨hy,sub_neg.mpr ((hChar y hy).mp hΩ)⟩
    · rintro ⟨hy,hneg⟩
      exact ⟨hy,(hChar y hy).mpr (sub_neg.mp hneg)⟩

end WeightedCalderon.GreenSource
