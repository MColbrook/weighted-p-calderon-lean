module

public import HalfspaceBanachFluxTrace

/-! Actual same-trace preservation of a joint geometry/state flux.
A genuine Banach-valued H1 geometry field Y is SHARED between the two
inputs. Only actual finite state-component differences need H10. Their
constructed finite absolute-sum H10 graph dominates the TRUE product
input difference, so the accepted Banach nonlinear trace construction
applies. Every actual weak-chain row contains BOTH geometry and state
derivatives. No autonomous chart fiction, coordinate-function L2 premise,
classical boundary gradient or output trace certificate is inserted.
Globally C1 Lipschitz joint flux structure is still an explicit generic
input; later actual smooth compact extensions discharge it.
Reuse attributed actual Banach product/chain and halfspace trace ideal.
New assembly Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_native_halfspace_H1_joint_flux_pair_with_H10_difference {m d e : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : F×EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); F))
    (P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin d)))
    (hT : ∀ j : Fin d,VectorValued.componentCLM j P-VectorValued.componentCLM j R ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1))) :
    ∃ Q S : Fin e → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (Q i) x=
          J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (S i) x=
          J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) x=
          fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)
            (Y.val (singleDerivIndex (m+1) k) x,P.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (S i) x=
          fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)
            (Y.val (singleDerivIndex (m+1) k) x,R.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ i : Fin e,Q i-S i ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := HalfSpace.upper (m+1))) := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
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
  let PY := nativeH1PairField D Y P
  let RY := nativeH1PairField D Y R
  have hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ‖PY.val (baseIndex (m+1) 1) x-RY.val (baseIndex (m+1) 1) x‖ ≤ baseCoordCLM A x := by
    filter_upwards [nativeH1PairField_coordinate_ae D Y P (baseIndex (m+1) 1),
      nativeH1PairField_coordinate_ae D Y R (baseIndex (m+1) 1),hA,ae_all_iff.mpr hTbase]
      with x hp hr hAx hTx
    change ‖(nativeH1PairField D Y P).val (baseIndex (m+1) 1) x-
      (nativeH1PairField D Y R).val (baseIndex (m+1) 1) x‖ ≤ _
    rw [hp,hr,hAx]
    calc
      _ = ‖P.val (baseIndex (m+1) 1) x-R.val (baseIndex (m+1) 1) x‖ := by
        simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      _ ≤ ∑ j : Fin d,|(P.val (baseIndex (m+1) 1) x-R.val (baseIndex (m+1) 1) x) j| :=
        EuclideanSpace.norm_le_sum_abs _
      _ = _ := Finset.sum_congr rfl (fun j hj => congrArg abs (hTx j).symm)
  obtain ⟨Q,S,hQ,hS,hDQ,hDS,hzero⟩ :=
    exists_native_halfspace_H1_Banach_flux_pair_with_H10_difference J hJ C hLip hJ0 PY RY A hdom
  have hPY := nativeH1PairField_coordinate_ae D Y P (baseIndex (m+1) 1)
  have hRY := nativeH1PairField_coordinate_ae D Y R (baseIndex (m+1) 1)
  have hDPY := ae_all_iff.mpr (fun k : Fin (m+1) =>
    nativeH1PairField_coordinate_ae D Y P (singleDerivIndex (m+1) k))
  have hDRY := ae_all_iff.mpr (fun k : Fin (m+1) =>
    nativeH1PairField_coordinate_ae D Y R (singleDerivIndex (m+1) k))
  refine ⟨Q,S,?_,?_,?_,?_,hzero⟩
  · filter_upwards [hQ,hPY] with x hx hp i
    exact (hx i).trans (congrArg (fun z : F×EuclideanSpace ℝ (Fin d) => J z i) hp)
  · filter_upwards [hS,hRY] with x hx hr i
    exact (hx i).trans (congrArg (fun z : F×EuclideanSpace ℝ (Fin d) => J z i) hr)
  · filter_upwards [hDQ,hPY,hDPY] with x hx hp hdp i k
    exact (hx i k).trans (congrArg₂ (fun z v : F×EuclideanSpace ℝ (Fin d) => fderiv ℝ J z v i) hp (hdp k))
  · filter_upwards [hDS,hRY,hDRY] with x hx hr hdr i k
    exact (hx i k).trans (congrArg₂ (fun z v : F×EuclideanSpace ℝ (Fin d) => fderiv ℝ J z v i) hr (hdr k))

end WeightedCalderon.CriticalRegularity
