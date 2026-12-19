module
public import HalfspaceCutoffTrace
public import HalfspacePositiveRows
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.Localized

/-! Actual compact localization of U-k on the unbounded halfspace.
The constant is multiplied by the genuine compact test, so every displayed
state is in actual H1 even though a bare nonzero constant need not be L2
on the halfspace. True weak product rows and completed trace multiplication
are derived, not supplied. These identities will build the normal-tail H10
test from an actual trace bound without assuming that U itself is H10.
Reuse: attributed PDEAtlas Team Apache-2.0 actual graph/cutoff/trace proofs,
immutable 5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 def halfspaceLevelCutoff {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  cutoffCLM ψ U-k • globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩

 theorem halfspace_globalTest_coordinate_ae {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (a : DerivIndex (m+1) 1) :
    (wkpCoordinateCLM a (globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => PDE.iteratedPartialDeriv a.toList ψ.toFun x := by
  rw [globalTestFunctionToUpperH1Linear_eq_mk]
  exact mkWkpSpaceOnOfContDiff_apply_ae (Ω := HalfSpace.upper (m+1)) ψ.toFun
    ψ.contDiff ψ.hasCompactSupport a

 theorem halfspaceLevelCutoff_base_ae {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (halfspaceLevelCutoff ψ k U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => ψ.toFun x*(wkpBaseCoordinateCLM U x-k) := by
  let G := globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩
  have hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] ψ.toFun := by
    simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      halfspace_globalTest_coordinate_ae ψ (baseIndex (m+1) 1)
  filter_upwards [cutoffCLM_base_apply_ae ψ U,hG,
    Lp.coeFn_sub (wkpBaseCoordinateCLM (cutoffCLM ψ U)) (k • wkpBaseCoordinateCLM G),
    Lp.coeFn_smul k (wkpBaseCoordinateCLM G)] with x hc hg hs hm
  change wkpBaseCoordinateCLM (cutoffCLM ψ U) x=ψ.toFun x*wkpBaseCoordinateCLM U x at hc
  change (wkpBaseCoordinateCLM (cutoffCLM ψ U)-k • wkpBaseCoordinateCLM G) x=_
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,hc,hg]
  ring

 theorem halfspaceLevelCutoff_derivative_ae {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceLevelCutoff ψ k U) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => ψ.toFun x*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x+
          PDE.iteratedPartialDeriv [i] ψ.toFun x*(wkpBaseCoordinateCLM U x-k) := by
  let G := globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩
  have hG : (wkpCoordinateCLM (singleDerivIndex (m+1) i) G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x => PDE.iteratedPartialDeriv [i] ψ.toFun x := by
    simpa only [singleDerivIndex_toList] using halfspace_globalTest_coordinate_ae ψ (singleDerivIndex (m+1) i)
  filter_upwards [cutoffCLM_singleDeriv_apply_ae ψ U i,hG,
    Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex (m+1) i) (cutoffCLM ψ U))
      (k • wkpCoordinateCLM (singleDerivIndex (m+1) i) G),
    Lp.coeFn_smul k (wkpCoordinateCLM (singleDerivIndex (m+1) i) G)] with x hc hg hs hm
  change wkpCoordinateCLM (singleDerivIndex (m+1) i) (cutoffCLM ψ U) x=
    ψ.toFun x*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x+
      PDE.iteratedPartialDeriv [i] ψ.toFun x*wkpBaseCoordinateCLM U x at hc
  change (wkpCoordinateCLM (singleDerivIndex (m+1) i) (cutoffCLM ψ U)-
    k • wkpCoordinateCLM (singleDerivIndex (m+1) i) G) x=_
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,hc,hg]
  ring

 theorem halfspaceLevelCutoff_trace_ae {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (trace m (halfspaceLevelCutoff ψ k U) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => ψ.toFun (joinTangentialNormal (y,0))*(trace m U y-k) := by
  let G := globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩
  have hG : (trace m G : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume]
      fun y => ψ.toFun (joinTangentialNormal (y,0)) := by
    change (trace m (globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩) : _ → ℝ)=ᵐ[volume] _
    rw [trace_smooth]
    exact globalTestFunctionBoundaryLinear_apply_ae m ⟨ψ,subset_univ _⟩
  have heq : trace m (halfspaceLevelCutoff ψ k U)=trace m (cutoffCLM ψ U)-k • trace m G := by
    simp only [halfspaceLevelCutoff,map_sub,map_smul]
    rfl
  filter_upwards [halfspace_Hilbert_trace_cutoff_ae ψ U,hG,
    Lp.coeFn_sub (trace m (cutoffCLM ψ U)) (k • trace m G),Lp.coeFn_smul k (trace m G)] with y hc hg hs hm
  rw [heq,hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,hc,hg]
  ring

end WeightedCalderon.Extension
