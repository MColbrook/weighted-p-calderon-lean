module

public import NativeNormalReferenceChain

/-! The SAME actual reference field expressed using the FULL normal state.
Its normal component is partial_n(W+H), and every transverse component is
partial_i H. Thus the normal unknown can be the true full normal gradient,
rather than a datum-shifted one that may stay nonzero at a genuine critical
point. Every native weak coordinate of this representation is identified.
No datum-normal smallness, boundary continuity, reference equality or
classical Hessian certificate is assumed. The earlier reference field and
Reuse attributed actual graph CLMs,
component reconstruction and real native weak coordinates. Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem nativeH1NormalReferenceField_as_fullNormal {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D) (k : Fin n) :
    nativeH1NormalReferenceField D W H k=
      VectorValued.ofComponentsCLM (fun i : Fin n =>
        if i=k then partialDerivCLM k (W+H) else partialDerivCLM i H) := by
  unfold nativeH1NormalReferenceField
  congr 1
  funext i
  by_cases hi : i=k
  · subst i
    simp only [ite_true,map_add]
  · simp only [hi,ite_false,zero_add]

theorem nativeH1NormalReferenceField_fullNormal_coordinate_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D)
    (k : Fin n) (a : DerivIndex n 1) :
    ((nativeH1NormalReferenceField D W H k).val a :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x =>
        EuclideanSpace.single k (wkpCoordinateCLM a (partialDerivCLM k (W+H)) x)+
          WithLp.toLp 2 (fun i : Fin n =>
            if i=k then 0 else wkpCoordinateCLM a (partialDerivCLM i H) x) := by
  let L : Fin n → WkpSpaceOn n 1 2 D := fun i =>
    if i=k then partialDerivCLM k (W+H) else partialDerivCLM i H
  rw [nativeH1NormalReferenceField_as_fullNormal]
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae L a] with x hx
  change (VectorValued.ofComponentsCLM L).val a x=_
  rw [hx]
  apply PiLp.ext
  intro i
  by_cases hi : i=k
  · subst i
    simp only [L,ite_true,PiLp.add_apply,PiLp.single_apply,add_zero,wkpCoordinateCLM_apply]
  · have hki : k ≠ i := Ne.symm hi
    simp only [L,hi,hki,ite_false,PiLp.add_apply,PiLp.single_apply,zero_add,wkpCoordinateCLM_apply]

end WeightedCalderon.CriticalRegularity
