module

public import NativeNormalReferenceFields

/-! Literal weak rows of the actual full and normal-reference fields.
Stored H2 weak-Hessian symmetry identifies the vector gradient row with
D(partial V), and every normal-reference row with
e_n*D_k(partial_n W)+D(partial_k H). No classical Hessian or chain-row
certificate is supplied. The actual component reconstruction is reused.
Adaptation/attribution: Statement AI's accepted arbitrary-domain H2 flux
constructor and pinned Apache-2.0 PDEAtlas weak-Hessian word proof; new
reference-field identification Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem nativeH1GradientField_derivative_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (V : WkpSpaceOn n 2 2 D) (k : Fin n) :
    ((nativeH1GradientField D V).val (singleDerivIndex n k) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] wkpGradientCLM (partialDerivCLM k V) := by
  filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin n => partialDerivCLM i V) (singleDerivIndex n k),
    wkpGradientCLM_apply_ae (partialDerivCLM k V)] with x hx hg
  change (VectorValued.ofComponentsCLM (fun i : Fin n => partialDerivCLM i V)).val (singleDerivIndex n k) x=_
  rw [hx]
  apply PiLp.ext
  intro i
  rw [hg i]
  change V.val (derivativeWordIndex [i] _ (singleDerivIndex n k)) x=
    V.val (derivativeWordIndex [k] _ (singleDerivIndex n i)) x
  rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) i k (by norm_num)]

theorem nativeH1NormalReferenceField_derivative_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n))) (W H : WkpSpaceOn n 2 2 D) (k j : Fin n) :
    ((nativeH1NormalReferenceField D W H k).val (singleDerivIndex n j) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n D] fun x =>
        EuclideanSpace.single k (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W) x)+
          wkpGradientCLM (partialDerivCLM j H) x := by
  filter_upwards [nativeH1NormalReferenceField_coordinate_ae D W H k (singleDerivIndex n j),
    wkpGradientCLM_apply_ae (partialDerivCLM j H)] with x hx hg
  rw [hx]
  congr 1
  apply PiLp.ext
  intro i
  rw [hg i]
  change H.val (derivativeWordIndex [i] _ (singleDerivIndex n j)) x=
    H.val (derivativeWordIndex [j] _ (singleDerivIndex n i)) x
  rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) i j (by norm_num)]

end WeightedCalderon.CriticalRegularity
