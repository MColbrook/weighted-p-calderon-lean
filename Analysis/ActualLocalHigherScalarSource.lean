module
public import ActualLocalScalarVectorHigherGraph
public import ActualLocalH1FluxScalarSource

/-! Actual higher Sobolev regularity of the scalar source -div Q.
Each genuine native Q_i in W^{r+1,2} constructs a native source in W^{r,2}.
Its base is the same negative divergence used by the established H1
integration-by-parts theorem. The local version identifies that source with
the ORIGINAL local scalar load; no derivative or global PDE certificate is
assumed. Codex AI, reusing attributed native word-derivative,
lower-order, H1 integration-by-parts and source-locality proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_higher_flux_scalar_source {n r : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n (r+1) 2 Ω) :
    let Q1 : Fin n → WkpSpaceOn n 1 2 Ω := fun i =>
      lowerOrderCLM (by omega : 1≤r+1) (Q i)
    ∃ F : WkpSpaceOn n r 2 Ω,
      wkpBaseCoordinateCLM F =
        -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q1 i)) ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ) =
          ⟪wkpBaseCoordinateCLM F,baseCoordCLM V⟫_ℝ := by
  classical
  dsimp only
  let Q1 : Fin n → WkpSpaceOn n 1 2 Ω := fun i =>
    lowerOrderCLM (by omega : 1≤r+1) (Q i)
  let F : WkpSpaceOn n r 2 Ω :=
    -(∑ i,derivativeWordCLM (n := n) (m := r+1) (r := r) (p := 2)
      (Ω := Ω) [i] (by simp only [List.length_singleton];omega) (Q i))
  have hQbase (i : Fin n) :
      wkpBaseCoordinateCLM (Q1 i)=wkpBaseCoordinateCLM (Q i) := by
    simp [Q1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply]
  have hFbase : wkpBaseCoordinateCLM F =
      -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q1 i)) := by
    simp only [F,map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (Q i).val (derivativeWordIndex [i] _ (baseIndex n r)) =
      (lowerOrderCLM (n := n) (k := 1) (m := r+1) (p := 2)
        (Ω := Ω) (by omega) (Q i)).val (singleDerivIndex n i)
    simp only [derivativeWordIndex_singleton_baseIndex,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
  obtain ⟨fbar,hbar,hWeak⟩ := exists_actual_native_H1_flux_scalar_source Q1
  refine ⟨F,hFbase,?_⟩
  intro V
  have h := hWeak V
  rw [hbar,← hFbase] at h
  simpa only [hQbase] using h

theorem exists_actual_local_native_higher_flux_scalar_source {n r : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (Q : Fin n → WkpSpaceOn n (r+1) 2 Ω)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hAgree : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      wkpBaseCoordinateCLM (Q i) x = q i x)
    (hLocal : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x = 0) →
      (∑ i,⟪q i,derivCoordCLM i V⟫_ℝ) = ⟪f,baseCoordCLM V⟫_ℝ) :
    let Q1 : Fin n → WkpSpaceOn n 1 2 Ω := fun i =>
      lowerOrderCLM (by omega : 1≤r+1) (Q i)
    ∃ F : WkpSpaceOn n r 2 Ω,
      wkpBaseCoordinateCLM F =
        -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q1 i)) ∧
      (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω ∩ S)] f ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ) =
          ⟪wkpBaseCoordinateCLM F,baseCoordCLM V⟫_ℝ := by
  classical
  dsimp only
  let Q1 : Fin n → WkpSpaceOn n 1 2 Ω := fun i =>
    lowerOrderCLM (by omega : 1≤r+1) (Q i)
  have hQbase (i : Fin n) :
      wkpBaseCoordinateCLM (Q1 i)=wkpBaseCoordinateCLM (Q i) := by
    simp [Q1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply]
  obtain ⟨F,hF,hFWeak⟩ := exists_actual_native_higher_flux_scalar_source Q
  obtain ⟨fbar,hbar,hbarAE,_⟩ :=
    exists_actual_local_native_H1_flux_scalar_source hΩ hS Q1 q f
      (fun i => by simpa only [hQbase] using hAgree i) hLocal
  have hFFbar : wkpBaseCoordinateCLM F = fbar := hF.trans hbar.symm
  exact ⟨F,hF,by simpa only [hFFbar] using hbarAE,hFWeak⟩

end WeightedCalderon.CriticalRegularity
