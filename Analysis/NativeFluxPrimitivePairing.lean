module

public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.Localized

/-!
# Actual H1 flux-primitive integration by parts against a cutoff H1 state

The product of a genuine smooth compact cutoff with an arbitrary native
H1 scalar is an actual H10 test. Its derivative is the true Leibniz sum.
The weak derivative of the H1 primitive is transferred onto that product
by the pinned H10 density theorem. No classical regularity or integration
by parts identity is a premise. This isolates the operation needed to
remove a singular upper-coefficient constant from a negative cross term.
Reuse: PDEAtlas Apache2.0 weakDerivative_integrationByParts_H10 and
cutoff graph coordinates. New adapter: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem native_flux_primitive_cutoff_integrationByParts {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (P T : WkpSpaceOn n 1 2 Ω) (k : Fin n)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hχ : tsupport χ.toFun ⊆ Ω) :
    ⟪wkpCoordinateCLM (singleDerivIndex n k) P,
      (testFunctionLpTop χ : DerivLp n ∞ Ω) • wkpBaseCoordinateCLM T⟫_ℝ =
      -⟪wkpBaseCoordinateCLM P,
        (testFunctionLpTop χ : DerivLp n ∞ Ω) • wkpCoordinateCLM (singleDerivIndex n k) T+
          partialTestFunctionLpTop (Ω := Ω) χ k • wkpBaseCoordinateCLM T⟫_ℝ := by
  have hw : HasWeakDerivativeOn (n := n) Ω [k]
      (wkpBaseCoordinateCLM P : EuclideanSpace ℝ (Fin n) → ℝ)
      (wkpCoordinateCLM (singleDerivIndex n k) P : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [firstDerivIndex_one,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply]
      using P.property.hasWeakDerivativeOn_first (by norm_num) k
  have hh := weakDerivative_integrationByParts_H10 k (wkpBaseCoordinateCLM P)
    (wkpCoordinateCLM (singleDerivIndex n k) P) hw (cutoffH1ToH10 hΩ χ hχ T)
  rw [derivCoordCLM_cutoffH1ToH10,baseCoordCLM_cutoffH1ToH10] at hh
  linarith


end WeightedCalderon.CriticalRegularity
