/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

public import SupportedCutoffEquation
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.Flux
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# Genuine zero-trace cutoff commutator

Adapted from the PDEAtlas cutoff-equation construction at commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
The state and its weak product rule are constructed by actual cutoffH10.
Only the locally cutoff-tested equation is needed; no global equation is assumed.
-/

@[expose] public section

open PDE (iteratedPartialDeriv)
open scoped Sobolev

noncomputable section

open TopologicalSpace
open scoped Distributions

namespace SobolevSpace.GraphSpace

open MeasureTheory Set Function ENNReal
open SobolevSpace.CompactSupportLocalization
open scoped BigOperators Topology

variable {n : ℕ} {Ω : Set (ℝ^n)}

/-- Convert an exact `L²` cutoff-coordinate identity into its pointwise
almost-everywhere representative. -/
private theorem baseCoordCLM_eq_cutoff_mul_ae
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (u0 : DerivLp n 2 Ω)
    (w : H¹₀(Ω))
    (hw : baseCoordCLM (n := n) (Ω := Ω) w =
      testFunctionLpTop (n := n) (Ω := Ω) ρ • u0) :
    ((baseCoordCLM (n := n) (Ω := Ω) w :
        ℝ^n → ℝ)) =ᵐ[domainMeasure n Ω] fun x ↦
      ρ.toFun x * (u0 : ℝ^n → ℝ) x := by
  rw [hw]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (testFunctionLpTop (n := n) (Ω := Ω) ρ) u0,
    testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ] with x h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Cutoff localization for zero-trace weak solutions.

Let the coefficient entries belong to `W^{1,∞}(Ω)`, and let `u ∈ H¹₀(Ω)`
solve `-∂ᵢ(aᵢⱼ∂ⱼu)=f`. For every smooth cutoff, this theorem constructs
`w=ρu` in `H¹₀(Ω)` and a scalar `g∈L²(Ω)` satisfying the localized
equation. No support condition on `ρ` is needed because `u` already has zero
trace. -/
theorem exists_H10_cutoff_equation_of_cutoff_tests
    (hΩopen : IsOpen Ω)
    (A : Fin n → Fin n → W^{1,∞}(Ω))
    (u : H¹₀(Ω))
    (f : DerivLp n 2 Ω)
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hu : ∀ v : H¹₀(Ω),
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ
          (((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
            DerivLp n ∞ Ω) • derivCoordCLM (n := n) (Ω := Ω) j u)
          (derivCoordCLM (n := n) (Ω := Ω) i (cutoffH10 hΩopen ρ v))) =
        inner ℝ f (baseCoordCLM (n := n) (Ω := Ω) (cutoffH10 hΩopen ρ v))) :
    ∃ w : H¹₀(Ω),
      ((baseCoordCLM (n := n) (Ω := Ω) w :
          ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
        ρ.toFun x *
          (baseCoordCLM (n := n) (Ω := Ω) u :
            ℝ^n → ℝ) x) ∧
      ∃ g : DerivLp n 2 Ω,
        ((g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
          ρ.toFun x * (f : ℝ^n → ℝ) x -
            (∑ i : Fin n, ∑ j : Fin n,
              ((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                  DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
                (derivCoordCLM (n := n) (Ω := Ω) j u :
                  ℝ^n → ℝ) x *
                iteratedPartialDeriv (n := n) [i] ρ.toFun x)) -
            (∑ i : Fin n, ∑ j : Fin n,
              (iteratedPartialDeriv (n := n) [j] ρ.toFun x *
                  (((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                      DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
                    (derivCoordCLM (n := n) (Ω := Ω) i u : ℝ^n → ℝ) x) +
                    ((((A i j : WkpAmbientOn n 1 ∞ Ω)
                      (singleDerivIndex n i) : DerivLp n ∞ Ω) :
                        ℝ^n → ℝ) x *
                      (baseCoordCLM (n := n) (Ω := Ω) u : ℝ^n → ℝ) x)) +
                iteratedPartialDeriv (n := n) [i, j] ρ.toFun x *
                  ((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                      DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
                    (baseCoordCLM (n := n) (Ω := Ω) u : ℝ^n → ℝ) x)))) ∧
        (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ) =ᵐ[
          domainMeasure n Ω] (g : ℝ^n → ℝ) ∧
        IsWeakDivergenceSolution
          (n := n) (Ω := Ω)
          (fun i j ↦ ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
            DerivLp n ∞ Ω)) g w := by
  obtain ⟨g, hgAE, hgSupport, hgWeak⟩ := exists_cutoff_equation_of_cutoff_tests hΩopen A
    (h10SubtypeL (n := n) (Ω := Ω) u) f ρ
    (by intro v; simpa only [wkpCoordinateCLM_h10SubtypeL] using hu v)
    (cutoffH10 hΩopen ρ u) fun j ↦ by
      simpa only [wkpCoordinateCLM_h10SubtypeL, wkpBaseCoordinateCLM_h10SubtypeL] using
        derivCoordCLM_cutoffH10 hΩopen ρ u j
  refine ⟨_, ?_, g, by simpa only [wkpCoordinateCLM_h10SubtypeL,
    wkpBaseCoordinateCLM_h10SubtypeL] using hgAE, hgSupport, hgWeak⟩
  simpa only [wkpBaseCoordinateCLM_h10SubtypeL] using baseCoordCLM_eq_cutoff_mul_ae ρ
    (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) (h10SubtypeL (n := n) (Ω := Ω) u))
    _ (by simpa only [wkpBaseCoordinateCLM_h10SubtypeL] using baseCoordCLM_cutoffH10 hΩopen ρ u)


end SobolevSpace.GraphSpace
