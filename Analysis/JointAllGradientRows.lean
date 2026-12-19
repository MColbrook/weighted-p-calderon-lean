module

public import JointFullNormalRows

/-! Every actual main component chain row for the curved source flux.
Proof reuse with attribution: JointFullNormalRows / JointFullNormalMatrix actual
native coefficient construction, joint chain rule and weak Hessian symmetry.
This new endpoint retains ALL main rows in addition to the normal/reference
system. No coefficient, chain row or equation certificate is added.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_joint_all_gradient_rows {m : ℕ}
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
      (∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H))))+
            GQ i (Fin.last m)) ∧
      (∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
        multiplicationCoefficientOperator B i (Fin.last m)
          (wkpCoordinateCLM (singleDerivIndex (m+1) l) (partialDerivCLM (Fin.last m) (W+H)))+
          (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H (Fin.last m) l j))+
            GS i l) ∧
      (∀ v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear (nativeNormalSkewCoefficient A B (Fin.last m))
          (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM (Fin.last m) (W+H)))
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) v)=
            -(∑ i,⟪nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i,
              wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)) ∧
      (∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l (W+H))))+
            GQ i l) := by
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
  have hAll (i l : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) l) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l (W+H))))+
            GQ i l := by
    apply native_joint_chain_coordinate_row J a A hA (Y.val (singleDerivIndex (m+1) l))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM l (W+H)))
      _ _ i (hGQ i l)
    filter_upwards [hrows.2.2.1,nativeH1GradientField_derivative_ae D (W+H) l] with x hx hp
    change P.val (singleDerivIndex (m+1) l) x=
      wkpGradientCLM (partialDerivCLM l (W+H)) x at hp
    exact (hx i l).trans (by rw [hp];rfl)
  have hmain (i : Fin (m+1)) :
      wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i)=
        (∑ j,multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+GQ i k := hAll i k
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
  refine ⟨A,B,GQ,GS,hA,hB,fun i j => ⟨hAcap i j,hBcap i j⟩,hGQ,hGS,hmain,href,?_,hAll⟩
  intro v
  exact native_full_normal_matrix_equation A B Q S N H (nativeFluxOwnLoad Q) GQ GS
    (native_flux_own_load_weak_equation Q) (fun i _hi => hrows.2.2.2.2 i) hmain href v

end WeightedCalderon.CriticalRegularity
