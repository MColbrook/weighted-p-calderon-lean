module
public import ActualLocalScalarCutoffEquation
public import NativeH1H10IntegrationByParts
public import NativeHigherTangentialH10
public import PDE.Elliptic.Regularity.Boundary.H2.NormalFluxRecovery.FlattenedH2
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Genuine local linear H2 construction from an ORIGINAL H10 weak state.
The actual vector H1 load is converted by true native IBP, an actual cutoff
globalizes ONLY the original local equation, and the pinned principal
upper H2 theorem constructs the SAME cutoff graph. No unknown H2 or
global-halfspace PDE is assumed. Actual global coefficient ellipticity
and Lipschitz native readings remain explicit coefficient hypotheses.
Codex AI; PDEAtlas Team Apache-2.0 native H2, graph uniqueness, trace
and attributed true local cutoff/IBP proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open SobolevSpace.CompactSupportLocalization
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_local_linear_cutoff_H2
    (A : Fin n→Fin n→W^{1,∞}(HalfSpace.upper n))
    (a : Fin n→Fin n→ℝ^n→ℝ) (C : Fin n→Fin n→NNReal)
    (hLip : ∀ i j,LipschitzWith (C i j) (a i j))
    (hRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    {α : ℝ}
    (hA : AEUniformlyElliptic
      (fun i j => wkpBaseCoordinateCLM (A i j)) α) (hα : 0<α)
    (U : H¹₀(HalfSpace.upper n))
    (F : Fin n→H¹(HalfSpace.upper n)) (f : DerivLp n 2 (HalfSpace.upper n))
    (Sroom : Set (ℝ^n))
    (hLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=(∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+
          ⟪f,baseCoordCLM V⟫_ℝ)
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom) :
    ∃ W : W^{2,2}(HalfSpace.upper n),
      lowerOrderCLM (by omega : 1≤2) W=
        (cutoffH10 (HalfSpace.isOpen_upper (n := n)) ρ U :
          H¹(HalfSpace.upper n)) ∧
      ∀ (w : List (Fin n)) (hlen : w.length+1≤2),
        (∀ i∈w,i≠PDE.Common.lastIndex (n := n)) →
        derivativeWordCLM (n := n) (m := 2) (r := 1) (p := 2)
          (Ω := HalfSpace.upper n) w hlen W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  let hO := HalfSpace.isOpen_upper (n := n)
  let G : DerivLp n 2 (HalfSpace.upper n) :=
    f-∑ i,wkpCoordinateCLM (singleDerivIndex n i) (F i)
  have hScalar (V : H¹₀(HalfSpace.upper n))
      (hSupport : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
        x∉Sroom → baseCoordCLM V x=0) :
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=⟪G,baseCoordCLM V⟫_ℝ := by
    have hIBP : (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)=
        -(∑ i,⟪wkpCoordinateCLM (singleDerivIndex n i) (F i),baseCoordCLM V⟫_ℝ) := by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => native_H1_H10_integration_by_parts (F i) i V
    rw [hLocal V hSupport,hIBP]
    simp only [G,inner_sub_left,sum_inner]
    ring
  obtain ⟨g,hg⟩ := exists_actual_local_scalar_cutoff_weak_solution
    hO A U G Sroom hScalar ρ hρS
  obtain ⟨W,hW⟩ := exists_flattened_h2
    (fun i j => wkpBaseCoordinateCLM (A i j)) a C hLip hRep hA hα
    g (cutoffH10 hO ρ U) hg
  have hId : lowerOrderCLM (by omega : 1≤2) W=
      (cutoffH10 hO ρ U : H¹(HalfSpace.upper n)) := by
    apply WkpSpaceOn.ext_of_base_ae hO
    simpa [baseRepresentative] using hW
  have hTrace : lowerOrderCLM (by omega : 1≤2) W∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
    rw [hId]
    exact (cutoffH10 hO ρ U).property
  exact ⟨W,hId,native_tangential_derivative_word_mem_H10 W hTrace⟩

end WeightedCalderon.CriticalRegularity
