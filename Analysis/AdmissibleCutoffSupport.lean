module
public import HalfspaceCutoffTail

/-! True support of every native row of an actual admissible cutoff graph.
The real product rule and support of actual classical cutoff derivatives
show that both base and derivative rows vanish off its topological support.
No PDE support certificate or continuity of the H1 state is assumed.
Reuse: attributed PDEAtlas Apache-2.0 actual cutoff coordinates and true
iterated-partial support theorem at immutable
5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem native_admissible_cutoff_base_zero_off {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) (hv : v.val = cutoffCLM ψ T) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∉ tsupport ψ.toFun → baseCoordCLM v x = 0 := by
  have hb : (baseCoordCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ψ.toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpBaseCoordinateCLM v.val : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [hv]
    exact cutoffCLM_base_apply_ae ψ T
  filter_upwards [hb] with x hx hs
  have hψ : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport hs
  rw [hx,hψ,zero_mul]

 theorem native_admissible_cutoff_derivative_zero_off {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) (hv : v.val = cutoffCLM ψ T) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∉ tsupport ψ.toFun → derivCoordCLM i v x = 0 := by
  have hd : (derivCoordCLM i v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ψ.toFun x*wkpCoordinateCLM (singleDerivIndex n i) T x+
        PDE.iteratedPartialDeriv [i] ψ.toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpCoordinateCLM (singleDerivIndex n i) v.val : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
    rw [hv]
    exact cutoffCLM_singleDeriv_apply_ae ψ T i
  filter_upwards [hd] with x hx hs
  have hψ : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport hs
  have hdψ : PDE.iteratedPartialDeriv [i] ψ.toFun x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hs (PDE.tsupport_iteratedPartialDeriv_subset [i] ψ.toFun h))
  rw [hx,hψ,hdψ,zero_mul,zero_mul,add_zero]

end WeightedCalderon.Extension
