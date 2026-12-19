module

public import NativeProductFluxChain
public import HalfspaceVectorFluxTrace

/-! True nonlinear same-trace preservation for arbitrary Banach-valued
native H1 inputs, including joint geometry/state products. A supplied
GENUINE H10 graph dominates the actual norm of the input difference;
true Lipschitz composition and the actual halfspace trace ideal then
CONSTRUCT H10 for every scalar output difference. This generic domination
interface is not a boundary-regularity certificate: downstream joint
reference constructors build the dominator from the real transverse H10
derivatives. No finite halfspace measure or classical representative.
Reuse attributed native Banach chain, genuine H10 order ideal and real
Lp representatives. Adaptation of the checked finite-component flux-pair
argument by Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem exists_native_halfspace_H1_Banach_flux_pair_with_H10_difference {m e : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : F → EuclideanSpace ℝ (Fin e))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); F))
    (A : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ‖P.val (baseIndex (m+1) 1) x-R.val (baseIndex (m+1) 1) x‖ ≤ baseCoordCLM A x) :
    ∃ Q S : Fin e → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (Q i) x=J (P.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (S i) x=J (R.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) x=
          fderiv ℝ J (P.val (baseIndex (m+1) 1) x) (P.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (S i) x=
          fderiv ℝ J (R.val (baseIndex (m+1) 1) x) (R.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ i : Fin e,Q i-S i ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := HalfSpace.upper (m+1))) := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  obtain ⟨Q,hQ,hDQ⟩ := exists_native_H1_zero_preserving_flux_of_Banach_H1 D J hJ C hLip hJ0 P
  obtain ⟨S,hS,hDS⟩ := exists_native_H1_zero_preserving_flux_of_Banach_H1 D J hJ C hLip hJ0 R
  refine ⟨Q,S,hQ,hS,hDQ,hDS,?_⟩
  intro i
  apply native_halfspace_mem_H10_of_abs_base_dominated ((C : ℝ) • A) (Q i-S i)
  have hscaled : (baseCoordCLM ((C : ℝ) • A) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x => (C : ℝ)*baseCoordCLM A x := by
    rw [map_smul]
    exact Lp.coeFn_smul (C : ℝ) (baseCoordCLM A)
  have hdifference : (wkpBaseCoordinateCLM (Q i-S i) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => wkpBaseCoordinateCLM (Q i) x-wkpBaseCoordinateCLM (S i) x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hQ,hS,hscaled,hdifference,hdom] with x hqx hsx hcx hdx hdomx
  change |wkpBaseCoordinateCLM (Q i-S i) x| ≤ baseCoordCLM ((C : ℝ) • A) x
  have hcomponent : wkpBaseCoordinateCLM (Q i-S i) x=
      J (P.val (baseIndex (m+1) 1) x) i-J (R.val (baseIndex (m+1) 1) x) i :=
    hdx.trans (congrArg₂ (fun a b : ℝ => a-b) (hqx i) (hsx i))
  rw [hcomponent,hcx]
  exact (EuclideanSpace.abs_apply_le_norm
    (J (P.val (baseIndex (m+1) 1) x)-J (R.val (baseIndex (m+1) 1) x)) i).trans
      ((hLip.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hdomx C.coe_nonneg))

end WeightedCalderon.CriticalRegularity
