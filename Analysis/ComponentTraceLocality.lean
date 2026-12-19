module

public import HalfspaceCutoffTrace
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-!
# Actual trace locality for physical-component windows

True native H1 graph uniqueness compares two compactly localized component
representatives. The genuine cutoff-trace product formula then transfers a
local component trace cap to the raw pullback wherever the smaller cutoff
is one. No continuous gradient or boundary evaluation of an interior AE
identity is used. Author: Codex AI; reuse the attributed
native graph uniqueness and actual cutoff Hilbert-trace multiplication.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_component_window_cutoff_eq {m : ℕ}
    (θ ξ β : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (R Z : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hR : baseRepresentative R =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun x => θ.toFun x*f x)
    (hZ : baseRepresentative Z =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun x => ξ.toFun x*f x)
    (hξ : ∀ x ∈ tsupport β.toFun,ξ.toFun x=1) :
    cutoffCLM β R=cutoffCLM (TestFunction.mul β θ) Z := by
  apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
  apply Lp.ext
  filter_upwards [cutoffCLM_base_apply_ae β R,cutoffCLM_base_apply_ae (TestFunction.mul β θ) Z,hR,hZ]
    with x hleft hright hr hz
  change baseRepresentative (cutoffCLM β R) x=baseRepresentative (cutoffCLM (TestFunction.mul β θ) Z) x
  change baseRepresentative (cutoffCLM β R) x=β.toFun x*baseRepresentative R x at hleft
  change baseRepresentative (cutoffCLM (TestFunction.mul β θ) Z) x=
    (TestFunction.mul β θ).toFun x*baseRepresentative Z x at hright
  rw [hleft,hright,hr,hz]
  have hmul : (TestFunction.mul β θ).toFun x=β.toFun x*θ.toFun x := rfl
  rw [hmul]
  by_cases hzero : β.toFun x=0
  · simp only [hzero,zero_mul]
  · rw [hξ x (subset_tsupport β.toFun hzero)]
    ring

 theorem actual_trace_bound_of_component_window {m : ℕ}
    (θ ξ β : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (R Z : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hR : baseRepresentative R =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun x => θ.toFun x*f x)
    (hZ : baseRepresentative Z =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun x => ξ.toFun x*f x)
    (hξ : ∀ x ∈ tsupport β.toFun,ξ.toFun x=1)
    (B C : ℝ) (hB : 0 ≤ B)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),|θ.toFun (joinTangentialNormal (y,0))|≤B)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m Z y|≤C) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),β.toFun (joinTangentialNormal (y,0))=1 →
      |trace m R y|≤B*C := by
  have heq := actual_component_window_cutoff_eq θ ξ β f R Z hR hZ hξ
  have hleft := WeightedCalderon.Extension.halfspace_Hilbert_trace_cutoff_ae β R
  have hright := WeightedCalderon.Extension.halfspace_Hilbert_trace_cutoff_ae (TestFunction.mul β θ) Z
  rw [heq] at hleft
  filter_upwards [hleft,hright,htrace] with y hl hr hz hβ
  have hrel := hl.symm.trans hr
  change β.toFun (joinTangentialNormal (y,0))*trace m R y=
    (β.toFun (joinTangentialNormal (y,0))*θ.toFun (joinTangentialNormal (y,0)))*trace m Z y at hrel
  simp only [hβ,one_mul] at hrel
  rw [hrel,abs_mul]
  exact mul_le_mul (hθ y) hz (abs_nonneg _) hB

end WeightedCalderon.CriticalRegularity
