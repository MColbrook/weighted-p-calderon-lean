module

public import GeometricTrace
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Scalar
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.SmoothMultiplier

/-!
# Actual compact smooth multipliers on scalar Sobolev spaces

This transfers PDEAtlas's proved Banach-valued Leibniz multiplier through its
proved isometric scalar identification. Its coordinate formula and vanishing
outside the literal cutoff support are actual a.e. statements. Reused source:
PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, rechecked at the project pins.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {n k : ℕ} (Ω : TopologicalSpace.Opens (Space n))
  (P : ENNReal) [Fact (1 ≤ P)]

def compactScalarSobolevMultiplier (χ : Space n → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    WkpSpaceOn n k P (Ω : Set (Space n)) →L[ℝ] WkpSpaceOn n k P (Ω : Set (Space n)) :=
  (SobolevSpace.VectorValued.scalarEquiv (n := n) (k := k) (p := P) (Ω := Ω)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SobolevSpace.VectorValued.compactSmoothMultiplierCLM (n := n) (k := k) (p := P) (Ω := Ω) (F := ℝ) χ hχ hχc).comp
      (SobolevSpace.VectorValued.scalarEquiv (n := n) (k := k) (p := P) (Ω := Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem compactScalarSobolevMultiplier_base_ae (χ : Space n → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (U : WkpSpaceOn n k P (Ω : Set (Space n))) :
    (wkpCoordinateCLM (baseIndex n k) (compactScalarSobolevMultiplier Ω P χ hχ hχc U) : Space n → ℝ)
      =ᵐ[domainMeasure Ω] (fun x => χ x * wkpCoordinateCLM (baseIndex n k) U x) := by
  exact SobolevSpace.VectorValued.compactSmoothMultiplierCLM_base_ae χ hχ hχc
    ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := k) (p := P) (Ω := Ω)).symm U)

theorem compactScalarSobolevMultiplier_zero_ae (χ : Space n → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (U : WkpSpaceOn n k P (Ω : Set (Space n))) :
    ∀ᵐ x ∂domainMeasure Ω, x ∉ tsupport χ →
      ∀ a : DerivIndex n k, wkpCoordinateCLM a (compactScalarSobolevMultiplier Ω P χ hχ hχc U) x = 0 := by
  exact SobolevSpace.VectorValued.compactSmoothMultiplierCLM_eq_zero_ae χ hχ hχc
    ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := k) (p := P) (Ω := Ω)).symm U)

end WeightedCalderon.WeakProblem

end
