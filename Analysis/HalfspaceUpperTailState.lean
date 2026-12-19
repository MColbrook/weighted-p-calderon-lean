module
public import HalfspaceUpperTail
public import HalfspacePositiveRows

/-! True upper tails of arbitrary H1 halfspace states, without a zero-trace premise.
Actual reflection, global zero-preserving Lipschitz ACL composition and
open-domain coordinate uniqueness give the completed H1 graph and exact
threshold indicator rows. Only the cutoff tail will later be proved H10
from its actual trace bound. No finite measure or continuity is assumed.
Reuse: PDEAtlas Team Apache-2.0 actual Lipschitz/Stampacchia/reflection proofs,
immutable 5667695a5658fd715b2b0066e961f33fe056b258, and the author's checked
scalar upperTailMap calculus. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 def halfspaceUpperTailState {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (k : ℝ) (hk : 0 ≤ k) (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1)) :=
  restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
    (lipschitzComposition (upperTailMap_lipschitz k) (upperTailMap_zero hk)
      (SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p) U))

 theorem halfspaceUpperTailState_base_ae {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (k : ℝ) (hk : 0 ≤ k) (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => max (wkpBaseCoordinateCLM U x-k) 0 := by
  let E := SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p)
  let S := lipschitzComposition (upperTailMap_lipschitz k) (upperTailMap_zero hk) (E U)
  have he := (SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := m+1) (p := p)).agree_ae U
  have hg := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1))))
    (lipschitzComposition_base_ae (upperTailMap_lipschitz k) (upperTailMap_zero hk) (E U))
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) S (baseIndex (m+1) 1),hg,he] with x hr hp hx
  exact hr.trans (hp.trans (congrArg (upperTailMap k) hx))

 theorem halfspace_H1_derivative_zero_on_level {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) (i : Fin (m+1)) (k : ℝ) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),wkpBaseCoordinateCLM U x=k →
      wkpCoordinateCLM (singleDerivIndex (m+1) i) U x=0 := by
  let EO := SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := m+1) (p := p)
  have hb := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (baseIndex (m+1) 1)
  have hd := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (singleDerivIndex (m+1) i)
  have hz := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1))))
    (derivative_eq_zero_ae_of_base_eq (EO.toContinuousLinearMap U) i k)
  filter_upwards [hb,hd,hz] with x hx hy hh hk
  exact hy.symm.trans (hh (hx.trans hk))

 theorem halfspaceUpperTailState_derivative_ae {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (k : ℝ) (hk : 0 ≤ k) (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceUpperTailState k hk U) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => if k < wkpBaseCoordinateCLM U x then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0 := by
  let E := SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p)
  let EO := SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := m+1) (p := p)
  let S := lipschitzComposition (upperTailMap_lipschitz k) (upperTailMap_zero hk) (E U)
  have hb := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (baseIndex (m+1) 1)
  have hd := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (singleDerivIndex (m+1) i)
  have hp := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1))))
    (lipschitzComposition_derivative_ae (upperTailMap_lipschitz k) (upperTailMap_zero hk) (E U) i)
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) S (singleDerivIndex (m+1) i),hp,hb,hd,
      halfspace_H1_derivative_zero_on_level U i k] with x hr hx hbase hderiv hz
  change wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceUpperTailState k hk U) x=_
  have H : wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspaceUpperTailState k hk U) x=
      deriv (upperTailMap k) (wkpBaseCoordinateCLM U x)*wkpCoordinateCLM (singleDerivIndex (m+1) i) U x :=
    hr.trans (hx.trans (congrArg₂ (fun s t : ℝ => deriv (upperTailMap k) s*t) hbase hderiv))
  rw [H]
  by_cases heq : wkpBaseCoordinateCLM U x=k
  · rw [hz heq,mul_zero,heq,ite_eq_right (lt_irrefl k)]
  · rw [deriv_upperTailMap_of_ne k _ heq]
    simp only [ite_mul,one_mul,zero_mul]

end WeightedCalderon.Extension
