module
public import NativeMatrixFlux
public import PDE.Spaces.Sobolev.Calculus.Product.Operator
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
import Mathlib.Tactic
/-! True W1-infinity matrix times actual H1 gradient rows constructs an L2
divergence and the literal all-H10 weak equation. Flux rows are genuine H1
products. No classical coefficient or solution derivative is assumed.
Pinned PDEAtlas product and all-H10 integration-by-parts proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_W1_matrix_flux_divergence
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (A : Fin n → Fin n → WkpSpaceOn n 1 ∞ Ω)
    (W : H10SpaceOn n Ω) (G : Fin n → H1SpaceOn n Ω)
    (hG : ∀ j,wkpBaseCoordinateCLM (G j)=
      wkpCoordinateCLM (singleDerivIndex n j) (W : H1SpaceOn n Ω)) :
    ∃ F : DerivLp n 2 Ω,
      ((F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] fun x =>
        ∑ i,∑ j,
          (wkpBaseCoordinateCLM (A i j) x*
              wkpCoordinateCLM (singleDerivIndex n i) (G j) x+
            wkpCoordinateCLM (singleDerivIndex n i) (A i j) x*
              wkpBaseCoordinateCLM (G j) x)) ∧
      ∀ V : H10SpaceOn n Ω,
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
          W V= -⟪F,baseCoordCLM V⟫_ℝ := by
  classical
  let B := fun i j => wkpBaseCoordinateCLM (A i j)
  let P (i j : Fin n) : H1SpaceOn n Ω :=
    w1TopMultiplierCLM hΩ (A i j) (G j)
  let Q (i : Fin n) : H1SpaceOn n Ω := ∑ j,P i j
  have hPbase (i j : Fin n) :
      wkpBaseCoordinateCLM (P i j)=
        multiplicationCoefficientOperator B i j (wkpBaseCoordinateCLM (G j)) := by
    apply Lp.ext
    have hp :
        (wkpBaseCoordinateCLM (P i j) : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n Ω] fun x =>
            B i j x*wkpBaseCoordinateCLM (G j) x := by
      simpa only [P,B,baseRepresentative,wkpBaseCoordinateCLM_apply] using
        w1TopMultiplierCLM_base_ae hΩ (A i j) (G j)
    exact hp.trans
      (multiplicationCoefficientOperator_apply_ae B i j (wkpBaseCoordinateCLM (G j))).symm
  have hQbase (i : Fin n) :
      wkpBaseCoordinateCLM (Q i)=actualMatrixFlux B (W : H1SpaceOn n Ω) i := by
    simp only [Q,map_sum,hPbase,hG,actualMatrixFlux]
  let F : DerivLp n 2 Ω := ∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)
  have hFsum :
      (F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => ∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i) x :=
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => wkpCoordinateCLM (singleDerivIndex n i) (Q i))
  have hQderiv (i : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n i) (Q i) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
          fun x => ∑ j,wkpCoordinateCLM (singleDerivIndex n i) (P i j) x := by
    simpa only [Q,map_sum] using Lp.coeFn_fun_finsetSum Finset.univ
      (fun j => wkpCoordinateCLM (singleDerivIndex n i) (P i j))
  have hPderiv (i j : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n i) (P i j) :
        EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] fun x =>
          wkpBaseCoordinateCLM (A i j) x*
              wkpCoordinateCLM (singleDerivIndex n i) (G j) x+
            wkpCoordinateCLM (singleDerivIndex n i) (A i j) x*
              wkpBaseCoordinateCLM (G j) x := by
    simpa only [P,wkpCoordinateCLM_apply,wkpBaseCoordinateCLM_apply] using
      w1TopMultiplierCLM_singleDeriv_apply_ae hΩ (A i j) (G j) i
  refine ⟨F,?_,?_⟩
  · filter_upwards [hFsum,ae_all_iff.mpr hQderiv,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hPderiv i))] with x hfx hqx hpx
    rw [hfx]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hqx i]
    exact Finset.sum_congr rfl (fun j hj => hpx i j)
  · intro V
    have hIBP (i : Fin n) :
        ⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ=
          -⟪wkpCoordinateCLM (singleDerivIndex n i) (Q i),baseCoordCLM V⟫_ℝ := by
      apply weakDerivative_integrationByParts_H10
      simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,
        wkpCoordinateCLM_apply] using (Q i).property (singleDerivIndex n i)
    change interiorVariableCoeffForm (multiplicationCoefficientOperator B)
      (W : H1SpaceOn n Ω) V= -⟪F,baseCoordCLM V⟫_ℝ
    rw [←actualMatrixFlux_pairing_eq_form B (W : H1SpaceOn n Ω) V]
    calc
      (∑ i,⟪actualMatrixFlux B (W : H1SpaceOn n Ω) i,derivCoordCLM i V⟫_ℝ)=
          ∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hQbase i]
      _ = ∑ i,-⟪wkpCoordinateCLM (singleDerivIndex n i) (Q i),baseCoordCLM V⟫_ℝ :=
        Finset.sum_congr rfl (fun i hi => hIBP i)
      _ = -⟪F,baseCoordCLM V⟫_ℝ := by
        simp only [F,sum_inner,Finset.sum_neg_distrib]

end WeightedCalderon.CriticalRegularity
end
