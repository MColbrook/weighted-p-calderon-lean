module

public import SupportedCoordinateWord
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Actual continuous fixed-support smooth-test embedding into EVERY finite
Sobolev graph on a finite-volume domain. Each true derivative word maps by a
native CLM into bounded continuous functions then actual L2; the finite native
ambient graph equals the ALREADY PROVED genuine Sobolev test embedding.
Continuity is derived on the actual graph subspace, without a desired embedding
or Sobolev norm certificate. Codex AI; Mathlib
Apache-2.0 bounded-continuous Lp CLM and PDEAtlas genuine test graph reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def supportedTestDerivativeLpCLM
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (a : List (Fin n)) :
    𝓓_{K}(E,ℝ) →L[ℝ] DerivLp n 2 Ω :=
  (BoundedContinuousFunction.toLp 2 (SobolevSpace.domainMeasure n Ω) ℝ).comp
    ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).comp
      (supportedCoordinateWordCLM K a))

theorem supportedTestDerivativeLpCLM_ae
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (a : List (Fin n)) (φ : 𝓓_{K}(E,ℝ)) :
    (supportedTestDerivativeLpCLM Ω K a φ : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] PDE.iteratedPartialDeriv a (φ : E → ℝ) := by
  have h := BoundedContinuousFunction.coeFn_toLp
    (p := 2) (μ := SobolevSpace.domainMeasure n Ω) (𝕜 := ℝ)
    (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
      (supportedCoordinateWordCLM K a φ))
  filter_upwards [h] with x hx
  change supportedTestDerivativeLpCLM Ω K a φ x = _
  calc
    _ = supportedCoordinateWordCLM K a φ x := hx
    _ = PDE.iteratedPartialDeriv a (φ : E → ℝ) x :=
      congrFun (supportedCoordinateWordCLM_apply K a φ) x

def supportedTestSobolevAmbientCLM
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (q : ℕ) :
    𝓓_{K}(E,ℝ) →L[ℝ] WkpAmbientOn n q 2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : DerivIndex n q => DerivLp n 2 Ω)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun a : DerivIndex n q =>
        supportedTestDerivativeLpCLM Ω K a.toList))

theorem supportedTestSobolevAmbientCLM_eq_global
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (q : ℕ) (φ : 𝓓_{K}(E,ℝ)) :
    supportedTestSobolevAmbientCLM Ω K q φ =
      (globalTestFunctionToWkpOn (n := n) (k := q) (p := 2) (Ω := Ω)
        (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ) :
          WkpAmbientOn n q 2 Ω) := by
  apply PiLp.ext
  intro a
  apply Lp.ext
  have hW := globalTestFunctionToWkpOn_coordinate_ae
    (n := n) (k := q) (p := 2) (Ω := Ω)
    (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ) a
  filter_upwards [supportedTestDerivativeLpCLM_ae Ω K a.toList φ,hW] with x hx hWx
  change supportedTestDerivativeLpCLM Ω K a.toList φ x = _
  exact hx.trans hWx.symm

def supportedTestSobolevCLM
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (q : ℕ) :
    𝓓_{K}(E,ℝ) →L[ℝ] WkpSpaceOn n q 2 Ω := by
  let L : 𝓓_{K}(E,ℝ) →ₗ[ℝ] WkpSpaceOn n q 2 Ω :=
    (globalTestFunctionToWkpOnLinear (n := n) (k := q) (p := 2) (Ω := Ω)).comp
      (TestFunction.ofSupportedInCLM ℝ
        (show (K : Set E) ⊆ (⊤ : Opens E) by simp)).toLinearMap
  refine {toLinearMap := L,cont := ?_}
  have he : (fun φ => (L φ).val) = supportedTestSobolevAmbientCLM Ω K q := by
    funext φ
    exact (supportedTestSobolevAmbientCLM_eq_global Ω K q φ).symm
  have hc : Continuous (fun φ => (L φ).val) := by
    rw [he]
    exact (supportedTestSobolevAmbientCLM Ω K q).continuous
  exact hc.subtype_mk (fun φ => (L φ).property)

theorem supportedTestSobolevCLM_apply
    (Ω : Set E) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (K : Compacts E) (q : ℕ) (φ : 𝓓_{K}(E,ℝ)) :
    supportedTestSobolevCLM Ω K q φ =
      globalTestFunctionToWkpOn (n := n) (k := q) (p := 2) (Ω := Ω)
        (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ) := rfl

end WeightedCalderon.DistributionRegularity
end
