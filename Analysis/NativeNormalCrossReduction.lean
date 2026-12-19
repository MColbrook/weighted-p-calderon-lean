module

public import NativePotentialCutoffCross

/-! Exact reduction of the full normal cutoff cross row.
Only the actual flux DIFFERENCE is H10. The normal-cutoff test for div S
is genuinely H10 because its smooth multiplier vanishes on the face.
Actual smooth mixed derivatives cancel the second-cutoff S terms.
No boundary trace of S is silently discarded and no reflected PDE or
desired energy bound is assumed. Source coefficient rows instantiate the
displayed derivative expression through the already proved normal law.
Reuse attributed native trace/kernel, compact Leibniz and Green proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem native_cutoff_mixed_partial_LpTop_comm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i j : Fin n) :
    partialTestFunctionLpTop (Ω := Ω) (nativeCutoffDerivativeProduct η i) j=
      partialTestFunctionLpTop (Ω := Ω) (nativeCutoffDerivativeProduct η j) i := by
  apply Lp.ext
  filter_upwards [partialTestFunctionLpTop_apply_ae (Ω := Ω)
    (nativeCutoffDerivativeProduct η i) j,
    partialTestFunctionLpTop_apply_ae (Ω := Ω)
      (nativeCutoffDerivativeProduct η j) i] with x hx hy
  rw [hx,hy]
  exact congrFun (nativeCutoffDerivativeProduct_partial_comm η i j) x

theorem native_halfspace_combined_cross_reference_reduction {m : ℕ}
    (Q S : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hzero : ∀ i,Q i-S i∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ y : EuclideanSpace ℝ (Fin m),
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) :
    let χ := fun i => nativeCutoffDerivativeProduct η i
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i-S i)+
        (if i=Fin.last m then f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l)
          else 0),
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ i) • wkpBaseCoordinateCLM T⟫_ℝ)=
      -(∑ i,⟪wkpBaseCoordinateCLM (Q i),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ i) •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ i) (Fin.last m) •
          wkpBaseCoordinateCLM T⟫_ℝ)+
      ⟪f,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ (Fin.last m)) •
        wkpBaseCoordinateCLM T⟫_ℝ+
      (∑ i,(⟪wkpBaseCoordinateCLM (S i),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ i) •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
        ⟪wkpBaseCoordinateCLM (S i),
          testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (χ (Fin.last m)) •
            wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)) := by
  classical
  dsimp only
  have hd (i : Fin (m+1)) :
      ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η (Fin.last m)) • wkpBaseCoordinateCLM T⟫_ℝ=
      -⟪wkpBaseCoordinateCLM (S i),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η (Fin.last m)) •
            wkpCoordinateCLM (singleDerivIndex (m+1) i) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η (Fin.last m)) i •
            wkpBaseCoordinateCLM T⟫_ℝ := by
    let v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
      ⟨cutoffCLM (nativeCutoffDerivativeProduct η (Fin.last m)) T,
        halfspace_normal_cutoff_derivative_product_mem_H10 η hη T⟩
    have h := native_H1_firstDerivative_H10_pairing (S i) i v
    change ⟪wkpBaseCoordinateCLM (S i),
      wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (cutoffCLM (nativeCutoffDerivativeProduct η (Fin.last m)) T)⟫_ℝ=
      -⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) (S i),
        wkpBaseCoordinateCLM
          (cutoffCLM (nativeCutoffDerivativeProduct η (Fin.last m)) T)⟫_ℝ at h
    rw [native_H1_cutoff_base_eq,native_H1_cutoff_derivative] at h
    linarith only [h]
  have hδ :
      (∑ i : Fin (m+1),⟪(if i=Fin.last m then
        f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l) else 0),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η i) • wkpBaseCoordinateCLM T⟫_ℝ)=
      ⟪f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η (Fin.last m)) • wkpBaseCoordinateCLM T⟫_ℝ := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i hi hni
      simp [hni]
    · simp
  simp only [inner_add_left,Finset.sum_add_distrib]
  rw [hδ,inner_add_left,sum_inner]
  simp_rw [native_halfspace_H10_primitive_cutoff_pairing (Q _-S _) T (hzero _)]
  simp_rw [hd,native_cutoff_mixed_partial_LpTop_comm η (Fin.last m)]
  simp only [map_sub,inner_sub_left,inner_add_right,
    Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

end WeightedCalderon.CriticalRegularity
