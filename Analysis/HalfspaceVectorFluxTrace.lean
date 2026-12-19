module

public import NativeVectorFluxChain
public import HalfspaceTraceIdeal
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-! True same-trace preservation for nonlinear vector H1 fluxes on a halfspace.
Each scalar input difference is an ACTUAL native H10 graph. A finite sum
of genuinely constructed H10 absolute values dominates the full vector
difference. Global Lipschitz composition constructs actual H1 output rows,
and the real halfspace order ideal gives H10 of EVERY output difference.
Neither input needs zero trace separately. No vector trace-composition,
continuous representative, finite measure or output admissibility
certificate is supplied. This applies to reference normal fluxes once
their real input difference is the true zero-trace tangent gradient.
Reuse attributed native vector-chain, halfspace trace/kernel and Mathlib
Lp/finite sum proofs. New assembly Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_native_halfspace_H10_sum_absolute_bases {m d : ℕ}
    (T : Fin d → H10SpaceOn (m+1) (HalfSpace.upper (m+1))) :
    ∃ W : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (baseCoordCLM W : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => ∑ j : Fin d,|baseCoordCLM (T j) x| := by
  classical
  choose A hA using fun j => exists_native_halfspace_H10_absolute_base (T j)
  refine ⟨∑ j : Fin d,A j,?_⟩
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => baseCoordCLM (A j)),
    ae_all_iff.mpr hA] with x hx hAx
  rw [hx]
  exact Finset.sum_congr rfl (fun j hj => hAx j)

theorem exists_native_halfspace_H1_flux_pair_with_H10_difference {m d e : ℕ}
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin d)))
    (hT : ∀ j : Fin d,VectorValued.componentCLM j P-VectorValued.componentCLM j R ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1))) :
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
  obtain ⟨Q,hQ,hDQ⟩ := exists_native_H1_zero_preserving_flux_of_vector_H1 D J hJ C hLip hJ0 P
  obtain ⟨S,hS,hDS⟩ := exists_native_H1_zero_preserving_flux_of_vector_H1 D J hJ C hLip hJ0 R
  let T (j : Fin d) : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    ⟨VectorValued.componentCLM j P-VectorValued.componentCLM j R,hT j⟩
  obtain ⟨A,hA⟩ := exists_native_halfspace_H10_sum_absolute_bases T
  have hTbase (j : Fin d) : (baseCoordCLM (T j) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => P.val (baseIndex (m+1) 1) x j-R.val (baseIndex (m+1) 1) x j := by
    change (wkpBaseCoordinateCLM (VectorValued.componentCLM j P-VectorValued.componentCLM j R) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM (VectorValued.componentCLM j P))
      (wkpBaseCoordinateCLM (VectorValued.componentCLM j R)),
      VectorValued.componentCLM_apply_ae j P (baseIndex (m+1) 1),
      VectorValued.componentCLM_apply_ae j R (baseIndex (m+1) 1)] with x hx hp hr
    change (wkpBaseCoordinateCLM (VectorValued.componentCLM j P)-
      wkpBaseCoordinateCLM (VectorValued.componentCLM j R)) x=
        wkpBaseCoordinateCLM (VectorValued.componentCLM j P) x-
          wkpBaseCoordinateCLM (VectorValued.componentCLM j R) x at hx
    change wkpBaseCoordinateCLM (VectorValued.componentCLM j P) x=P.val (baseIndex (m+1) 1) x j at hp
    change wkpBaseCoordinateCLM (VectorValued.componentCLM j R) x=R.val (baseIndex (m+1) 1) x j at hr
    exact hx.trans (congrArg₂ (fun a b : ℝ => a-b) hp hr)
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
  filter_upwards [hQ,hS,hA,hscaled,hdifference,ae_all_iff.mpr hTbase]
    with x hqx hsx hAx hcx hdx htx
  change |wkpBaseCoordinateCLM (Q i-S i) x| ≤ baseCoordCLM ((C : ℝ) • A) x
  have hcomponent : wkpBaseCoordinateCLM (Q i-S i) x=
      J (P.val (baseIndex (m+1) 1) x) i-J (R.val (baseIndex (m+1) 1) x) i :=
    hdx.trans (congrArg₂ (fun a b : ℝ => a-b) (hqx i) (hsx i))
  have hright : baseCoordCLM ((C : ℝ) • A) x=(C : ℝ)*(∑ j : Fin d,|baseCoordCLM (T j) x|) :=
    hcx.trans (congrArg (fun t : ℝ => (C : ℝ)*t) hAx)
  rw [hcomponent,hright]
  have hnorm : ‖P.val (baseIndex (m+1) 1) x-R.val (baseIndex (m+1) 1) x‖ ≤
      ∑ j : Fin d,|baseCoordCLM (T j) x| := by
    calc
      _ ≤ ∑ j : Fin d,|(P.val (baseIndex (m+1) 1) x-R.val (baseIndex (m+1) 1) x) j| :=
        EuclideanSpace.norm_le_sum_abs _
      _ = _ := Finset.sum_congr rfl (fun j hj => congrArg abs (htx j).symm)
  exact (EuclideanSpace.abs_apply_le_norm
    (J (P.val (baseIndex (m+1) 1) x)-J (R.val (baseIndex (m+1) 1) x)) i).trans
      ((hLip.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hnorm C.coe_nonneg))

end WeightedCalderon.CriticalRegularity
