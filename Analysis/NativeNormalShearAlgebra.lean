module
public import NativeNormalShearH1
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
import Mathlib.Tactic

/-! Actual shear inverse, L-infinity times L2 product, L2 pairing and inverse
H1 graph transport. These identities use true measure-preserving pullbacks and
the actual weak base, not representative or change-of-variables certificates.
Mathlib Lp/inner isometries and PDEAtlas weak-base uniqueness (Apache-2.0)
reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalPointShear_apply_neg_apply
    (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeNormalPointShear v (nativeNormalPointShear (-v) x) = x := by
  apply (tangentialNormalContinuousLinearEquiv (n := m)).injective
  simp [nativeNormalPointShear,normalPointShear,sub_neg_eq_add]
  rfl

theorem nativeNormalPointShear_neg_apply_apply
    (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin (m+1))) :
    nativeNormalPointShear (-v) (nativeNormalPointShear v x) = x := by
  simpa only [neg_neg] using nativeNormalPointShear_apply_neg_apply (-v) x

theorem nativeNormalShearLp_product
    (v : EuclideanSpace ℝ (Fin m))
    (a : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (u : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearLp v (a • u) =
      nativeNormalShearLp v a • nativeNormalShearLp v u := by
  have hp : ((a • u : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x => a x*u x :=
    mulLpLeft_apply_ae a u
  have he := nativeNormalShearLp_ae_of_ae_eq v (a • u) _ hp
  have ha := nativeNormalShearLp_ae v a
  have hu := nativeNormalShearLp_ae v u
  have hg := mulLpLeft_apply_ae (p := (2 : ENNReal))
    (nativeNormalShearLp v a) (nativeNormalShearLp v u)
  change ((nativeNormalShearLp v a • nativeNormalShearLp v u :
      DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (fun x => nativeNormalShearLp v a x*nativeNormalShearLp v u x) at hg
  apply Lp.ext
  filter_upwards [he,ha,hu,hg] with x heq haq huq hgq
  rw [heq,hgq,haq,huq]

theorem nativeNormalShearLp_inner
    (v : EuclideanSpace ℝ (Fin m))
    (u w : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    ⟪nativeNormalShearLp v u,nativeNormalShearLp v w⟫_ℝ = ⟪u,w⟫_ℝ :=
  (nativeNormalShearLp v).inner_map_map u w

theorem nativeNormalShearLp_neg_left {p : ENNReal} [Fact (1 ≤ p)]
    (v : EuclideanSpace ℝ (Fin m))
    (u : DerivLp (m+1) p (HalfSpace.upper (m+1))) :
    nativeNormalShearLp (-v) (nativeNormalShearLp v u) = u := by
  apply Lp.ext
  have hp := (nativeNormalPointShear_measurePreserving_upper (-v)).quasiMeasurePreserving.ae_eq_comp
    (nativeNormalShearLp_ae v u)
  filter_upwards [nativeNormalShearLp_ae (-v) (nativeNormalShearLp v u),hp]
    with x ho hi
  exact ho.trans (hi.trans (congrArg (fun z => u z)
    (nativeNormalPointShear_apply_neg_apply v x)))

theorem nativeNormalShearLp_neg_right {p : ENNReal} [Fact (1 ≤ p)]
    (v : EuclideanSpace ℝ (Fin m))
    (u : DerivLp (m+1) p (HalfSpace.upper (m+1))) :
    nativeNormalShearLp v (nativeNormalShearLp (-v) u) = u := by
  simpa only [neg_neg] using nativeNormalShearLp_neg_left (-v) u

theorem nativeNormalShearH1_neg_left
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearH1 (-v) (nativeNormalShearH1 v U) = U := by
  apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
  apply Lp.ext
  have hp := (nativeNormalPointShear_measurePreserving_upper (-v)).quasiMeasurePreserving.ae_eq_comp
    (nativeNormalShearH1_base_ae v U)
  filter_upwards [nativeNormalShearH1_base_ae (-v) (nativeNormalShearH1 v U),hp]
    with x ho hi
  exact ho.trans (hi.trans (congrArg (fun z => wkpBaseCoordinateCLM U z)
    (nativeNormalPointShear_apply_neg_apply v x)))

theorem nativeNormalShearH1_neg_right
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearH1 v (nativeNormalShearH1 (-v) U) = U := by
  simpa only [neg_neg] using nativeNormalShearH1_neg_left (-v) U

end WeightedCalderon.CriticalRegularity
