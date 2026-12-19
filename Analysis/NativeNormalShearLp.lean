module
public import NativeNormalPointShear
public import NativeParityLpProduct
import Mathlib.Tactic

/-! Actual native halfspace measure preservation and Lp composition by the
normal shear. All exponents, including infinity, use the true volume pullback;
the representative identity is proved with genuine AE transport.
Mathlib's measure-preserving Lp linear isometry and PDEAtlas halfspace
geometry are reused (Apache-2.0). Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalPointShear_preimage_upper
    (v : EuclideanSpace ℝ (Fin m)) :
    nativeNormalPointShear v ⁻¹' HalfSpace.upper (m+1) = HalfSpace.upper (m+1) := by
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  ext x
  simp only [mem_preimage,HalfSpace.upper,mem_ofPred_eq,hlast,
    nativeNormalPointShear_height]

theorem nativeNormalPointShear_measurePreserving_upper
    (v : EuclideanSpace ℝ (Fin m)) :
    MeasurePreserving (nativeNormalPointShear v)
      (domainMeasure (m+1) (HalfSpace.upper (m+1)))
      (domainMeasure (m+1) (HalfSpace.upper (m+1))) := by
  have h := (nativeNormalPointShear_measurePreserving v).restrict_preimage
    (HalfSpace.measurableSet_upper (m+1))
  simpa only [nativeNormalPointShear_preimage_upper,domainMeasure] using h

def nativeNormalShearLp {p : ENNReal} [Fact (1 ≤ p)]
    (v : EuclideanSpace ℝ (Fin m)) :
    DerivLp (m+1) p (HalfSpace.upper (m+1)) →ₗᵢ[ℝ]
      DerivLp (m+1) p (HalfSpace.upper (m+1)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (nativeNormalPointShear v)
    (nativeNormalPointShear_measurePreserving_upper v)

theorem nativeNormalShearLp_ae {p : ENNReal} [Fact (1 ≤ p)]
    (v : EuclideanSpace ℝ (Fin m))
    (u : DerivLp (m+1) p (HalfSpace.upper (m+1))) :
    (nativeNormalShearLp v u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => u (nativeNormalPointShear v x) := by
  exact Lp.coeFn_compMeasurePreserving u
    (nativeNormalPointShear_measurePreserving_upper v)

theorem nativeNormalShearLp_ae_of_ae_eq {p : ENNReal} [Fact (1 ≤ p)]
    (v : EuclideanSpace ℝ (Fin m))
    (u : DerivLp (m+1) p (HalfSpace.upper (m+1)))
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) :
    (nativeNormalShearLp v u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => f (nativeNormalPointShear v x) :=
  (nativeNormalShearLp_ae v u).trans
    ((nativeNormalPointShear_measurePreserving_upper v).quasiMeasurePreserving.ae_eq_comp hf)

end WeightedCalderon.CriticalRegularity
