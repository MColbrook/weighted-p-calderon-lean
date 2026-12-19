module

public import NativeCutoffLoadZero

/-! True zero-source compact core in ANY differentiation coordinate.
Attributed proof reuse: NativeCutoffLoadZero actual L2 multiplier argument.
No globally zero load or source derivative is assumed.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem native_component_strip_scalar_source_terms_zero {m : ℕ}
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (l : Fin (m+1))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hf : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → f x=0) :
    ⟪f,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
      wkpCoordinateCLM (singleDerivIndex (m+1) l) T⟫_ℝ=0 ∧
    ⟪f,testFunctionLpTop (Ω := HalfSpace.upper (m+1))
      (nativeCutoffDerivativeProduct η l) • wkpBaseCoordinateCLM T⟫_ℝ=0 := by
  constructor
  · apply native_cutoff_load_inner_zero_of_ae_core
    filter_upwards [hf] with x hx
    intro hη2
    apply hx
    intro hz
    apply hη2
    change η.toFun x*η.toFun x=0
    rw [hz,zero_mul]
  · apply native_cutoff_load_inner_zero_of_ae_core
    filter_upwards [hf] with x hx
    intro hηd
    apply hx
    intro hz
    apply hηd
    change η.toFun x*PDE.partialDeriv l η.toFun x=0
    rw [hz,zero_mul]

end WeightedCalderon.CriticalRegularity
