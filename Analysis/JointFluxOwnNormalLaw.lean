module

public import HalfspaceJointFluxTrace
public import NativeReferenceNormalEquation
public import NativeFluxOwnLoad

/-! Actual joint nonlinear flux/reference law with a CONSTRUCTED L2 load.
True shared H1 geometry/state graphs and genuine H10 input differences
construct actual H1 nonlinear outputs. Their actual negative divergence
defines the scalar L2 load, so its all-H10 equation and the reference law
against EVERY H1 test are proved, not assumed. The local source is then
identified by NativeFluxOwnLoad from the true original cutoff equation.
No original global extended PDE is inferred outside the core. This is a
generic functional assembly before actual source chart matching.
Reuse attributed actual Banach joint chain/trace and genuine native weak
divergence/reference identities. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_joint_flux_reference_own_normal_law {m : ℕ}
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
      EuclideanSpace ℝ (Fin (m+1)))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (Y P R : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
      Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
    (hT : ∀ j : Fin (m+1),VectorValued.componentCLM j P-VectorValued.componentCLM j R ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1))) :
    ∃ Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (Q i) x=J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i,
        wkpBaseCoordinateCLM (S i) x=J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) x=
          fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,P.val (baseIndex (m+1) 1) x)
            (Y.val (singleDerivIndex (m+1) k) x,P.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),∀ i k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (S i) x=
          fderiv ℝ J (Y.val (baseIndex (m+1) 1) x,R.val (baseIndex (m+1) 1) x)
            (Y.val (singleDerivIndex (m+1) k) x,R.val (singleDerivIndex (m+1) k) x) i) ∧
      (∀ i : Fin (m+1),Q i-S i ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := HalfSpace.upper (m+1))) ∧
      (∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=
          ⟪nativeFluxOwnLoad Q,baseCoordCLM v⟫_ℝ) ∧
      (∀ v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        (∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i),
          wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)=
          -⟪nativeFluxOwnLoad Q,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ+
            ∑ i,(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (S i),
              wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ-
                ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i),
                  wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ)) := by
  obtain ⟨Q,S,hQ,hS,hDQ,hDS,hzero⟩ :=
    exists_native_halfspace_H1_joint_flux_pair_with_H10_difference J hJ C hLip hJ0 Y P R hT
  refine ⟨Q,S,hQ,hS,hDQ,hDS,hzero,native_flux_own_load_weak_equation Q,?_⟩
  exact native_halfspace_reference_normal_flux_equation_all_H1 Q S (nativeFluxOwnLoad Q)
    (native_flux_own_load_weak_equation Q) (fun i _hi => hzero i)

end WeightedCalderon.CriticalRegularity
