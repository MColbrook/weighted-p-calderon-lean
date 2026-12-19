module

public import JointFluxCoefficientRows
public import NativeFullNormalMatrix
public import NativeFullNormalReference

/-! Genuine full-normal matrix realization for actual joint native fluxes.
The actual state-Jacobian L-infinity coefficients and spatial L2 loads
are constructed from the true joint map. Native H2 Hessian symmetry and
the SAME reference-field reconstruction discharge every chain-row input
of the generic skew-matrix identity. The resulting equation holds for
EVERY H1 test, with no symmetry/zero-trace premise on that test and no
assumed transformed coefficient or normal equation. All actual geometry
chain terms and the true divergence load remain in the constructed
vector load. Constants here retain fixed-map/cap dependence.
Reuse attributed native joint chain, actual weak H2 coordinate symmetry,
finite Lp reconstruction and exact nonsymmetric reference algebra.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

theorem nativeFullNormalReference_coordinate_eq_tuple {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D)
    (k : Fin n) (a : DerivIndex n 1) :
    (nativeH1NormalReferenceField D W H k).val a=
      Lp.euclideanTuple (fun j : Fin n =>
        if j=k then wkpCoordinateCLM a (partialDerivCLM k (W+H))
        else wkpCoordinateCLM a (partialDerivCLM j H)) := by
  let F : Fin n → WkpSpaceOn n 1 2 D := fun j =>
    if j=k then partialDerivCLM k (W+H) else partialDerivCLM j H
  let X : Fin n → DerivLp n 2 D := fun j =>
    if j=k then wkpCoordinateCLM a (partialDerivCLM k (W+H))
    else wkpCoordinateCLM a (partialDerivCLM j H)
  have hFX (j : Fin n) : wkpCoordinateCLM a (F j)=X j := by
    by_cases hj : j=k <;> simp only [F,X,hj,ite_true,ite_false]
  apply Lp.ext
  rw [nativeH1NormalReferenceField_as_fullNormal]
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae F a,Lp.euclideanTuple_apply_ae X] with x hf hx
  change (VectorValued.ofComponentsCLM F).val a x=Lp.euclideanTuple X x
  rw [hf]
  apply PiLp.ext
  intro j
  rw [hx j,← hFX j]
  rfl

theorem exists_actual_joint_full_normal_matrix {m : ℕ}
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J)
    (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hrows : NativeJointFluxPairRows J Y
      (nativeH1GradientField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ (W+H))
      (nativeH1NormalReferenceField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ W H (Fin.last m)) Q S) :
    let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
      ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
    let P := nativeH1GradientField D (W+H)
    let R := nativeH1NormalReferenceField D W H (Fin.last m)
    ∃ (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
      (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      (∀ i j,(A i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => jointFluxStateEntry J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x) i j) ∧
      (∀ i j,(B i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => jointFluxStateEntry J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x) i j) ∧
      (∀ i j,‖A i j‖≤C ∧ ‖B i j‖≤C) ∧
      (∀ i l,(GQ i l : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)
          (Y.val (singleDerivIndex (m+1) l) x,0) i) ∧
      (∀ i l,(GS i l : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)
          (Y.val (singleDerivIndex (m+1) l) x,0) i) ∧
      ∀ v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
          (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H)))
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
            -(∑ i,⟪nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i,
              wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ) := by
  intro D P R
  let k := Fin.last m
  let N := partialDerivCLM k (W+H)
  let a := fun x => (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)
  let b := fun x => (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)
  have ha : AEStronglyMeasurable a (domainMeasure (m+1) (HalfSpace.upper (m+1))) :=
    (Lp.memLp (Y.val (baseIndex (m+1) 1))).aestronglyMeasurable.prodMk
      (Lp.memLp (P.val (baseIndex (m+1) 1))).aestronglyMeasurable
  have hb : AEStronglyMeasurable b (domainMeasure (m+1) (HalfSpace.upper (m+1))) :=
    (Lp.memLp (Y.val (baseIndex (m+1) 1))).aestronglyMeasurable.prodMk
      (Lp.memLp (R.val (baseIndex (m+1) 1))).aestronglyMeasurable
  obtain ⟨A,hA,hAcap⟩ := exists_actual_native_joint_state_coefficients J hJ C hLip a ha
  obtain ⟨B,hB,hBcap⟩ := exists_actual_native_joint_state_coefficients J hJ C hLip b hb
  obtain ⟨GQ,hGQ⟩ := exists_actual_native_joint_geometry_rows J hJ C hLip a ha
    (fun l => Y.val (singleDerivIndex (m+1) l))
  obtain ⟨GS,hGS⟩ := exists_actual_native_joint_geometry_rows J hJ C hLip b hb
    (fun l => Y.val (singleDerivIndex (m+1) l))
  have hmain (i : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+GQ i k := by
    apply native_joint_chain_coordinate_row J a A hA (Y.val (singleDerivIndex (m+1) k))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) N) _ _ i (hGQ i k)
    filter_upwards [hrows.2.2.1,nativeH1GradientField_derivative_ae D (W+H) k] with x hx hp
    change P.val (singleDerivIndex (m+1) k) x=wkpGradientCLM N x at hp
    exact (hx i k).trans (by rw [hp];rfl)
  have href (i l : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
        multiplicationCoefficientOperator B i k (wkpCoordinateCLM (singleDerivIndex (m+1) l) N)+
          (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H k l j))+GS i l := by
    classical
    let X : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) := fun j =>
      if j=k then wkpCoordinateCLM (singleDerivIndex (m+1) l) N
      else wkpCoordinateCLM (singleDerivIndex (m+1) l) (partialDerivCLM j H)
    have hR : R.val (singleDerivIndex (m+1) l)=Lp.euclideanTuple X :=
      nativeFullNormalReference_coordinate_eq_tuple D W H k (singleDerivIndex (m+1) l)
    have ht : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i) x=
          fderiv ℝ J (b x) (Y.val (singleDerivIndex (m+1) l) x,Lp.euclideanTuple X x) i := by
      filter_upwards [hrows.2.2.2.1] with x hx
      exact (hx i l).trans (by rw [hR])
    rw [native_joint_chain_coordinate_row J b B hB (Y.val (singleDerivIndex (m+1) l))
      X _ _ i (hGS i l) ht]
    have hX (j : Fin (m+1)) : X j=
        (if j=k then wkpCoordinateCLM (singleDerivIndex (m+1) l) N else 0)+
          nativeTangentDatumRow H k l j := by
      by_cases hj : j=k <;> simp only [X,nativeTangentDatumRow,hj,ite_true,ite_false,add_zero,zero_add]
    simp only [hX,map_add,Finset.sum_add_distrib]
    congr 1
    congr 1
    have hi (j : Fin (m+1)) : multiplicationCoefficientOperator B i j
        (if j=k then wkpCoordinateCLM (singleDerivIndex (m+1) l) N else 0)=
          if j=k then multiplicationCoefficientOperator B i j
            (wkpCoordinateCLM (singleDerivIndex (m+1) l) N) else 0 := by
      by_cases hj : j=k <;> simp only [hj,ite_true,ite_false,map_zero]
    simp only [hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨A,B,GQ,GS,hA,hB,fun i j => ⟨hAcap i j,hBcap i j⟩,hGQ,hGS,?_⟩
  intro v
  exact native_full_normal_matrix_equation A B Q S N H (nativeFluxOwnLoad Q) GQ GS
    (native_flux_own_load_weak_equation Q) (fun i _hi => hrows.2.2.2.2 i) hmain href v

end WeightedCalderon.CriticalRegularity
