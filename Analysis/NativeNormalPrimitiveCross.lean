module

public import NativeFullNormalPrimitiveRows
public import HalfspaceNormalCutoffAdmissibility

/-! Exact integration of the COMBINED actual normal cutoff cross row.
The true H10 difference Q-S transfers its normal derivative with no
boundary term. The true radial-flat eta*D_normal eta multiplier makes
the div(S) test H10 even though S and the scalar state need not be H10.
Thus both operations use actual admissibility, with no discarded S trace.
All source/position/datum terms remain in the literal full-normal load;
no leading-load bound, energy inequality or oscillation is asserted.
Reuse attributed native Green/trace/cutoff and actual source chain algebra.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_H10_primitive_derivative_cutoff_pairing {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hP : P∈(h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (i : Fin (m+1))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
        (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T)⟫_ℝ=
      -⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i •
            wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T)+
        (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T)+
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η)
            (Fin.last m) • wkpBaseCoordinateCLM T))⟫_ℝ := by
  have hh := native_halfspace_H10_primitive_cutoff_pairing P T hP
    (nativeCutoffDerivativeProduct η i)
  rw [nativeCutoffDerivativeProduct_LpTop,nativeCutoffDerivativeProduct_partialLpTop] at hh
  simpa only [lpSMul_top_top_two_assoc,Lp.smul_add] using hh

theorem native_halfspace_reference_divergence_cutoff_pairing {m : ℕ}
    (S : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ y : EuclideanSpace ℝ (Fin m),
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) :
    ⟪∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
        (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) • wkpBaseCoordinateCLM T)⟫_ℝ=
      -∑ l,⟪wkpBaseCoordinateCLM (S l),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) •
            wkpCoordinateCLM (singleDerivIndex (m+1) l) T)+
        (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η l •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) • wkpBaseCoordinateCLM T)+
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single (Fin.last m) 1) η) l •
              wkpBaseCoordinateCLM T))⟫_ℝ := by
  let χ := nativeCutoffDerivativeProduct η (Fin.last m)
  let v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    ⟨cutoffCLM χ T,halfspace_normal_cutoff_derivative_product_mem_H10 η hη T⟩
  have ht (l : Fin (m+1)) :
      ⟪wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) • wkpBaseCoordinateCLM T)⟫_ℝ=
      -⟪wkpBaseCoordinateCLM (S l),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) •
            wkpCoordinateCLM (singleDerivIndex (m+1) l) T)+
        (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η l •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) • wkpBaseCoordinateCLM T)+
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single (Fin.last m) 1) η) l •
              wkpBaseCoordinateCLM T))⟫_ℝ := by
    have h := native_H1_firstDerivative_H10_pairing (S l) l v
    change ⟪wkpBaseCoordinateCLM (S l),
      wkpCoordinateCLM (singleDerivIndex (m+1) l) (cutoffCLM χ T)⟫_ℝ=
      -⟪wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
        wkpBaseCoordinateCLM (cutoffCLM χ T)⟫_ℝ at h
    have hh : ⟪wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
        wkpBaseCoordinateCLM (cutoffCLM χ T)⟫_ℝ=
      -⟪wkpBaseCoordinateCLM (S l),
        wkpCoordinateCLM (singleDerivIndex (m+1) l) (cutoffCLM χ T)⟫_ℝ := by
      linarith only [h]
    rw [native_H1_cutoff_base_eq,native_H1_cutoff_derivative] at hh
    dsimp only [χ] at hh
    rw [nativeCutoffDerivativeProduct_LpTop,nativeCutoffDerivativeProduct_partialLpTop] at hh
    simpa only [lpSMul_top_top_two_assoc,Lp.smul_add] using hh
  rw [sum_inner]
  simp only [ht,Finset.sum_neg_distrib]

theorem native_full_normal_combined_primitive_cutoff_identity {m : ℕ}
    (A B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (Q S : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1)→Fin (m+1)→DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hmain : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+GQ i (Fin.last m))
    (href : ∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
      multiplicationCoefficientOperator B i (Fin.last m)
        (wkpCoordinateCLM (singleDerivIndex (m+1) l) N)+
        (∑ j,multiplicationCoefficientOperator B i j
          (nativeTangentDatumRow H (Fin.last m) l j))+GS i l)
    (hzero : ∀ i,Q i-S i∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ y : EuclideanSpace ℝ (Fin m),
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) :
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η
    let d (i : Fin (m+1)) : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i
    let e (i j : Fin (m+1)) : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) :=
      partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) j
    (∑ i,⟪(∑ j,multiplicationCoefficientOperator
        (nativeNormalSkewCoefficient A B (Fin.last m)) i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+
          nativeFullNormalLoad B H f GQ GS (Fin.last m) i,
      q • (d i • wkpBaseCoordinateCLM T)⟫_ℝ)=
    -(∑ i,⟪wkpBaseCoordinateCLM (Q i-S i),
      q • (d i • wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T)+
        (d (Fin.last m) • (d i • wkpBaseCoordinateCLM T)+
          q • (e i (Fin.last m) • wkpBaseCoordinateCLM T))⟫_ℝ)+
      ⟪f,q • (d (Fin.last m) • wkpBaseCoordinateCLM T)⟫_ℝ-
      (∑ l,⟪wkpBaseCoordinateCLM (S l),
        q • (d (Fin.last m) • wkpCoordinateCLM (singleDerivIndex (m+1) l) T)+
          (d l • (d (Fin.last m) • wkpBaseCoordinateCLM T)+
            q • (e (Fin.last m) l • wkpBaseCoordinateCLM T))⟫_ℝ) := by
  classical
  dsimp only
  simp_rw [native_full_normal_flux_row_as_difference A B Q S N H f GQ GS
    (Fin.last m) hmain href]
  simp only [inner_add_left,Finset.sum_add_distrib]
  have hδ :
      (∑ i : Fin (m+1),⟪(if i=Fin.last m then
        f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l) else 0),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T)⟫_ℝ)=
      ⟪f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
          (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η (Fin.last m) • wkpBaseCoordinateCLM T)⟫_ℝ := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i hi hni
      simp [hni]
    · simp
  rw [hδ,inner_add_left,native_halfspace_reference_divergence_cutoff_pairing S T η hη]
  simp_rw [native_halfspace_H10_primitive_derivative_cutoff_pairing
    (Q _-S _) T (hzero _) _ η]
  simp only [Finset.sum_neg_distrib]
  abel

end WeightedCalderon.CriticalRegularity
