module
public import ActualLocalUpperHigherGraph
public import NativeH1H10IntegrationByParts
/-! Direct genuine LOCAL scalar-plus-vector higher graph gain. The actual
native H1/H10 integration by parts constructs q-div F in W(k,2); the
local cutoff commutator and principal regularity construct the next state
graph. Original data need not satisfy any global PDE. Codex AI;
PDEAtlas native IBP, cutoff and principal proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped Sobolev ENNReal Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_local_higher_graph_of_scalar_vector_forcing
    (k : ℕ) (hk : 0<k)
    (A : Fin n→Fin n→W^{k+1,∞}(HalfSpace.upper n))
    (a : Fin n→Fin n→ℝ^n→ℝ)
    (C : Fin n→Fin n→NNReal)
    (haLip : ∀ i j,LipschitzWith (C i j) (a i j))
    (haRep : ∀ i j,(wkpBaseCoordinateCLM (A i j) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] a i j)
    {alpha : ℝ}
    (hA : AEUniformlyElliptic (n := n) (Ω := HalfSpace.upper n)
      (fun i j => wkpBaseCoordinateCLM (A i j)) alpha)
    (hnormal : 2≤k → NormalCoefficientCompactPerturbation k A)
    (F : Fin n→W^{k+1,2}(HalfSpace.upper n))
    (f : W^{k,2}(HalfSpace.upper n))
    (U : W^{k+1,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤k+1) U∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (Sroom : Set (ℝ^n))
    (hLocal : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
        x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤k+1) U,hTrace⟩ V=
          (∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V))+
          inner ℝ (wkpBaseCoordinateCLM f) (baseCoordCLM V))
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom) :
    ∃ (W : W^{k+2,2}(HalfSpace.upper n)) (G : W^{k,2}(HalfSpace.upper n)),
      (baseRepresentative W =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => ρ.toFun x*wkpBaseCoordinateCLM U x) ∧
      ((tsupport ρ.toFun).indicator (baseRepresentative G)
        =ᵐ[domainMeasure n (HalfSpace.upper n)] baseRepresentative G) ∧
      ∃ hW : lowerOrderCLM (by omega : 1≤k+2) W∈
          (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule,
        IsWeakDivergenceSolution
          (fun i j => wkpBaseCoordinateCLM (A i j)) (wkpBaseCoordinateCLM G)
          ⟨lowerOrderCLM (by omega : 1≤k+2) W,hW⟩ ∧
        ∀ (w : List (Fin n)) (hlen : w.length+1≤k+2),
          (∀ i∈w,i≠PDE.Common.lastIndex (n := n)) →
          derivativeWordCLM (n := n) (m := k+2) (r := 1) (p := 2)
            (Ω := HalfSpace.upper n) w hlen W∈
            (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  classical
  let F1 (i : Fin n) : H¹(HalfSpace.upper n) :=
    lowerOrderCLM (n := n) (k := 1) (m := k+1) (p := 2)
      (Ω := HalfSpace.upper n) (by omega) (F i)
  let Q : W^{k,2}(HalfSpace.upper n) :=
    f-∑ i,derivativeWordCLM (n := n) (m := k+1) (r := k) (p := 2)
      (Ω := HalfSpace.upper n) [i] (by simp only [List.length_singleton];omega) (F i)
  have hFbase (i : Fin n) : wkpBaseCoordinateCLM (F1 i)=wkpBaseCoordinateCLM (F i) := by
    simp [F1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply]
  have hQbase : wkpBaseCoordinateCLM Q=wkpBaseCoordinateCLM f-
      ∑ i,wkpCoordinateCLM (singleDerivIndex n i) (F1 i) := by
    simp only [Q,map_sub,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (F i).val (derivativeWordIndex [i] _ (baseIndex n k))=
      (lowerOrderCLM (n := n) (k := 1) (m := k+1) (p := 2)
        (Ω := HalfSpace.upper n) (by omega) (F i)).val (singleDerivIndex n i)
    simp only [derivativeWordIndex_singleton_baseIndex,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
  have hScalar : ∀ V : H¹₀(HalfSpace.upper n),
      (∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
        x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤k+1) U,hTrace⟩ V=
          inner ℝ (wkpBaseCoordinateCLM Q) (baseCoordCLM V) := by
    intro V hV
    rw [hLocal V hV,hQbase,inner_sub_left,sum_inner]
    have hSum : (∑ i,inner ℝ (wkpBaseCoordinateCLM (F i)) (derivCoordCLM i V))=
        -(∑ i,inner ℝ (wkpCoordinateCLM (singleDerivIndex n i) (F1 i))
          (baseCoordCLM V)) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←hFbase i]
      exact native_H1_H10_integration_by_parts (F1 i) i V
    rw [hSum]
    ring
  exact exists_actual_local_upper_higher_cutoff_graph
    k hk A a C haLip haRep hA hnormal Q U hTrace Sroom hScalar ρ hρS

end WeightedCalderon.CriticalRegularity
