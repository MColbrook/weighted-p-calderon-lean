module
public import ExteriorGlobalSobolev
public import FiniteLpVector

/-! True vector Lq membership/norm from actual exterior H10 component graphs.
The literal actual gated gradient map agrees AE with the native component
bases. Genuine finite Lp tuple assembly and proved Hilbert algebra give
the displayed dimension factor. No vector membership or norm estimate is
assumed. Reuse attributed actual finite-vector Lp proof by Analytic AI,
PDEAtlas Team Apache-2.0 tuple constructors and Mathlib; Codex AI assembly.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 theorem exterior_weighted_vector_memLp_norm_sq {n : ℕ} {Ω : Set (Space n)}
    {q : ENNReal} [Fact (1 ≤ q)] (p ε L A r τ : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) (G : Fin n → H10SpaceOn n Ω)
    (hbase : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,∀ i,
      baseRepresentative (G i).val x=nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ)
        (wkpGradientCLM U x) i)
    (hmem : ∀ i,MemLp (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)) :
    MemLp (fun x => nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ)
      (wkpGradientCLM U x)) q (SobolevSpace.domainMeasure n Ω) ∧
    (eLpNorm (fun x => nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ)
      (wkpGradientCLM U x)) q (SobolevSpace.domainMeasure n Ω)).toReal^2 ≤
        (n : ℝ)*(∑ i : Fin n,((eLpNorm (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)).toReal)^2) := by
  let f := fun x => nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ) (wkpGradientCLM U x)
  have hc (i : Fin n) : (fun x => f x i)=ᵐ[SobolevSpace.domainMeasure n Ω] baseCoordCLM (G i) := by
    filter_upwards [hbase] with x hx
    change f x i=baseRepresentative (G i).val x
    exact (hx i).symm
  have hmf (i : Fin n) : MemLp (fun x => f x i) q (SobolevSpace.domainMeasure n Ω) :=
    MemLp.ae_eq (hc i).symm (hmem i)
  obtain ⟨hm,hn⟩ := euclidean_memLp_and_norm_sq_of_components (SobolevSpace.domainMeasure n Ω) f hmf
  have heq : (∑ i : Fin n,((eLpNorm (fun x => f x i) q (SobolevSpace.domainMeasure n Ω)).toReal)^2)=
      ∑ i : Fin n,((eLpNorm (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)).toReal)^2 :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun z : ENNReal => z.toReal^2) (eLpNorm_congr_ae (hc i)))
  rw [heq] at hn
  exact ⟨hm,hn⟩

end WeightedCalderon.Extension
