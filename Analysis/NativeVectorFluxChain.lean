module

public import NativeL2Linearization

/-! Actual scalar H1 flux rows from an ARBITRARY vector-valued native H1 field.
The globally C1 Lipschitz map fixes zero, so its genuine L2 superposition
exists even on an unbounded domain. Actual vector weak-chain rows and
coordinate projections construct every scalar H1 output and its literal
derivative. No potential/gradient, finite volume, classical representative
or composition certificate is supplied. This is the general native vector
constructor underlying the accepted H2-gradient specialization.
Reuse/adaptation: Statement AI's exists_native_H1_zero_preserving_flux_of_H2
construction, directly using pinned Apache-2.0 PDEAtlas VectorValued
compositionOfMemLp/component proofs and Mathlib true Lp superposition.
New generalization Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem exists_native_H1_zero_preserving_flux_of_vector_H1 {n d e : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (P : W^{1,2}(D; EuclideanSpace ℝ (Fin d))) :
    ∃ Q : Fin e → WkpSpaceOn n 1 2 D,
      (∀ᵐ x ∂domainMeasure n D,∀ i,
        wkpBaseCoordinateCLM (Q i) x=J (P.val (baseIndex n 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure n D,∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x=
          fderiv ℝ J (P.val (baseIndex n 1) x) (P.val (singleDerivIndex n k) x) i) := by
  have hbound (z : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ J z‖ ≤ C :=
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hbase : MemLp (fun x => J (P.val (baseIndex n 1) x)) 2 (domainMeasure n D) :=
    hLip.comp_memLp hJ0 (Lp.memLp _)
  let R := VectorValued.compositionOfMemLp hJ hbound P hbase
  let Q (i : Fin e) : WkpSpaceOn n 1 2 D := VectorValued.componentCLM i R
  refine ⟨Q,?_,?_⟩
  · have hQ := ae_all_iff.mpr fun i => VectorValued.componentCLM_apply_ae i R (baseIndex n 1)
    filter_upwards [hQ,VectorValued.compositionOfMemLp_base_ae hJ hbound P hbase] with x hx hR
    intro i
    exact (hx i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin e) => z i) hR)
  · have hQ := ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      VectorValued.componentCLM_apply_ae i R (singleDerivIndex n k)
    have hR := ae_all_iff.mpr fun k => VectorValued.compositionOfMemLp_derivative_ae hJ hbound P hbase k
    filter_upwards [hQ,hR] with x hx hRx
    intro i k
    exact (hx i k).trans (congrArg (fun z : EuclideanSpace ℝ (Fin e) => z i) (hRx k))

end WeightedCalderon.CriticalRegularity
