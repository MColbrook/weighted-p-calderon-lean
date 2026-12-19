module

public import NormalReferencePrimitiveLocalization
public import NativeProductFluxChain
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Scalar

/-! Constructed native H1 normal-reference primitive graphs with literal weak rows.
The global compact C1 Lipschitz primitive is CONSTRUCTED from the genuine
C1 reference flux. Native scalar/product codomain maps and the proved
Nemytskii chain construct each actual H1 output. On the true position/state
core, its base is the actual interval primitive and its weak row retains
both parameter and normal-state derivatives. No H1 output, chain row,
zero trace, boundary cancellation or regularity estimate is assumed.
Reuse pinned Apache-2.0 PDEAtlas scalar isometry and actual native Banach
chain, with the attributed real C1 primitive construction.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem clm_product_vector_scalar_apply {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n)×ℝ→L[ℝ]EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    A (v,a)=A (v,0)+a • A (0,1) := by
  have heq : (v,a)=(v,0)+a • (0,(1 : ℝ)) := by
    apply Prod.ext <;> simp
  rw [heq,map_add,map_smul]

theorem exists_actual_native_H1_normal_reference_primitive {d n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ 1 F)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ 1 r) (k : Fin n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (R : ℝ)
    (Y : W^{1,2}(D; EuclideanSpace ℝ (Fin n))) (N : WkpSpaceOn d 1 2 D) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (J : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
      (C : ℝ≥0) (Q : Fin n→WkpSpaceOn d 1 2 D),
      IsOpen V ∧ K⊆V ∧ ContDiff ℝ 1 J ∧ HasCompactSupport J ∧
      LipschitzWith C J ∧ J 0=0 ∧
      (∀ᵐ x ∂domainMeasure d D,
        ∀ i,wkpBaseCoordinateCLM (Q i) x=
          J (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) i) ∧
      (∀ᵐ x ∂domainMeasure d D,
        Y.val (baseIndex d 1) x∈V → |N.val (baseIndex d 1) x|<R →
        (∀ i,wkpBaseCoordinateCLM (Q i) x=
          (∫ t in (0 : ℝ)..N.val (baseIndex d 1) x,
            F (Y.val (baseIndex d 1) x,
              r (Y.val (baseIndex d 1) x)+t • EuclideanSpace.single k 1)) i) ∧
        ∀ i j,wkpCoordinateCLM (singleDerivIndex d j) (Q i) x=
          ((∫ t in (0 : ℝ)..N.val (baseIndex d 1) x,
            fderiv ℝ F (Y.val (baseIndex d 1) x,
              r (Y.val (baseIndex d 1) x)+t • EuclideanSpace.single k 1)
              (Y.val (singleDerivIndex d j) x,
                fderiv ℝ r (Y.val (baseIndex d 1) x) (Y.val (singleDerivIndex d j) x)))+
            (N.val (singleDerivIndex d j) x) •
              F (Y.val (baseIndex d 1) x,
                r (Y.val (baseIndex d 1) x)+
                  N.val (baseIndex d 1) x • EuclideanSpace.single k 1)) i) := by
  obtain ⟨V,J,C,hV,hKV,hJ,hJc,hLip,hJ0,heq,hd⟩ :=
    exists_actual_localized_normal_reference_primitive F hF r hr k K hK R
  let NB : W^{1,2}(D; ℝ) := VectorValued.scalarEquiv.symm N
  let P := nativeH1PairField D Y NB
  obtain ⟨Q,hQ,hDQ⟩ := exists_native_H1_zero_preserving_flux_of_Banach_H1 D J hJ C hLip hJ0 P
  have hP0 := nativeH1PairField_coordinate_ae D Y NB (baseIndex d 1)
  have hPj := ae_all_iff.mpr fun j : Fin d =>
    nativeH1PairField_coordinate_ae D Y NB (singleDerivIndex d j)
  refine ⟨V,J,C,Q,hV,hKV,hJ,hJc,hLip,hJ0,?_,?_⟩
  · filter_upwards [hQ,hP0] with x hx hp
    intro i
    change P.val (baseIndex d 1) x=
      (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) at hp
    exact (hx i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
      (congrArg J hp))
  · filter_upwards [hQ,hDQ,hP0,hPj] with x hx hdx hp hpj
    intro hy hs
    change P.val (baseIndex d 1) x=
      (Y.val (baseIndex d 1) x,N.val (baseIndex d 1) x) at hp
    have hValue := heq (Y.val (baseIndex d 1) x) hy (N.val (baseIndex d 1) x) hs.le
    have hDeriv := hd (Y.val (baseIndex d 1) x) hy (N.val (baseIndex d 1) x) hs
    constructor
    · intro i
      exact (hx i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
        ((congrArg J hp).trans hValue))
    · intro i j
      have hpj' := hpj j
      change P.val (singleDerivIndex d j) x=
        (Y.val (singleDerivIndex d j) x,N.val (singleDerivIndex d j) x) at hpj'
      have hi := hdx i j
      rw [hp,hpj'] at hi
      rw [clm_product_vector_scalar_apply,hDeriv.1,hDeriv.2] at hi
      exact hi

end WeightedCalderon.CriticalRegularity
