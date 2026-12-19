module

public import NativeVectorFluxChain
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Operators

/-! Actual joint native H1 inputs and nonlinear weak-chain rows.
Two genuine Banach-valued H1 graphs form a genuine PRODUCT-valued graph
using the proved codomain injection CLMs. Every actual weak coordinate
is identified with the pair of the two original coordinates. The actual
zero-preserving globally C1 Lipschitz composition construction is extended
to arbitrary Banach input, including that product. This supplies joint
geometry/state compositions without pretending that an unbounded
coordinate function belongs to L2. Any later geometry graph is still
constructed separately; no curved PDE or coefficient bound is asserted.
Reuse pinned Apache-2.0 PDEAtlas codomain CLMs and vector Nemytskii; the
accepted finite-dimensional native chain proof is adapted literally.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def nativeH1PairField {n : ℕ}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (P : W^{1,2}(D; F)) (Q : W^{1,2}(D; G)) : W^{1,2}(D; F×G) :=
  VectorValued.mapCLM (ContinuousLinearMap.inl ℝ F G) P+
    VectorValued.mapCLM (ContinuousLinearMap.inr ℝ F G) Q

theorem nativeH1PairField_coordinate_ae {n : ℕ}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (P : W^{1,2}(D; F)) (Q : W^{1,2}(D; G)) (a : DerivIndex n 1) :
    ((nativeH1PairField D P Q).val a : EuclideanSpace ℝ (Fin n) → F×G)
      =ᵐ[domainMeasure n D] fun x => (P.val a x,Q.val a x) := by
  let A := VectorValued.mapCLM (ContinuousLinearMap.inl ℝ F G) P
  let B := VectorValued.mapCLM (ContinuousLinearMap.inr ℝ F G) Q
  have hab : (nativeH1PairField D P Q).val a=A.val a+B.val a := by
    change VectorValued.coordinateCLM a (A+B)=
      VectorValued.coordinateCLM a A+VectorValued.coordinateCLM a B
    exact map_add _ _ _
  rw [hab]
  filter_upwards [Lp.coeFn_add (A.val a) (B.val a),
    VectorValued.mapCLM_apply_ae (ContinuousLinearMap.inl ℝ F G) P a,
    VectorValued.mapCLM_apply_ae (ContinuousLinearMap.inr ℝ F G) Q a] with x ha hp hq
  change (A.val a+B.val a) x=(P.val a x,Q.val a x)
  change (A.val a+B.val a) x=A.val a x+B.val a x at ha
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add] using
      ha.trans (congrArg₂ (fun u v : F×G => u+v) hp hq)

theorem exists_native_H1_zero_preserving_flux_of_Banach_H1 {n e : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (J : F → EuclideanSpace ℝ (Fin e))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J) (hJ0 : J 0=0)
    (P : W^{1,2}(D; F)) :
    ∃ Q : Fin e → WkpSpaceOn n 1 2 D,
      (∀ᵐ x ∂domainMeasure n D,∀ i,
        wkpBaseCoordinateCLM (Q i) x=J (P.val (baseIndex n 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure n D,∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x=
          fderiv ℝ J (P.val (baseIndex n 1) x) (P.val (singleDerivIndex n k) x) i) := by
  have hbound (z : F) : ‖fderiv ℝ J z‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hLip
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
