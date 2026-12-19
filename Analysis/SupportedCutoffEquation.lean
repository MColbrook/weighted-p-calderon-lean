/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

public import PDE.Elliptic.Variational.DivergenceForm
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.Flux
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# Actual cutoff commutator from cutoff-tested equations

Adapted from PDEAtlas CutoffEquation/WeakEquation.lean at immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
The full L2 commutator construction is retained. The starting equation is
required only on the actual tests cutoffH10 rho v used by that construction.
This generic lemma does not assert that any weighted source satisfies the premise.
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

/-- Shared cutoff-equation computation for an `H¹` weak solution and an
`H¹₀` field whose derivative coordinates satisfy the cutoff product rule. -/
theorem exists_cutoff_equation_of_cutoff_tests
    (hΩopen : IsOpen Ω)
    (A : Fin n → Fin n → W^{1,∞}(Ω))
    (u : H¹(Ω))
    (f : DerivLp n 2 Ω)
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hu : ∀ v : H¹₀(Ω),
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ
          (((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
            DerivLp n ∞ Ω) •
            wkpCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω)
              (singleDerivIndex (n := n) j) u)
          (derivCoordCLM (n := n) (Ω := Ω) i (cutoffH10 hΩopen ρ v))) =
        inner ℝ f (baseCoordCLM (n := n) (Ω := Ω) (cutoffH10 hΩopen ρ v)))
    (w : H¹₀(Ω))
    (hwDerivCoord : ∀ j : Fin n,
      derivCoordCLM (n := n) (Ω := Ω) j w =
        testFunctionLpTop (n := n) (Ω := Ω) ρ •
            wkpCoordinateCLM
              (n := n) (m := 1) (p := 2) (Ω := Ω)
              (singleDerivIndex (n := n) j) u +
          partialTestFunctionLpTop (n := n) (Ω := Ω) ρ j •
            wkpBaseCoordinateCLM
              (n := n) (m := 1) (p := 2) (Ω := Ω) u) :
    ∃ g : DerivLp n 2 Ω,
      ((g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
        ρ.toFun x * (f : ℝ^n → ℝ) x -
          (∑ i : Fin n, ∑ j : Fin n,
            ((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
              (wkpCoordinateCLM
                  (n := n) (m := 1) (p := 2) (Ω := Ω)
                  (singleDerivIndex (n := n) j) u : ℝ^n → ℝ) x *
              iteratedPartialDeriv (n := n) [i] ρ.toFun x)) -
          (∑ i : Fin n, ∑ j : Fin n,
            (iteratedPartialDeriv (n := n) [j] ρ.toFun x *
                (((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                    DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
                  (wkpCoordinateCLM
                      (n := n) (m := 1) (p := 2) (Ω := Ω)
                      (singleDerivIndex (n := n) i) u :
                    ℝ^n → ℝ) x) +
                  ((((A i j : WkpAmbientOn n 1 ∞ Ω)
                    (singleDerivIndex n i) : DerivLp n ∞ Ω) :
                      ℝ^n → ℝ) x *
                    (wkpBaseCoordinateCLM
                        (n := n) (m := 1) (p := 2) (Ω := Ω) u :
                      ℝ^n → ℝ) x)) +
              iteratedPartialDeriv (n := n) [i, j] ρ.toFun x *
                ((((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                    DerivLp n ∞ Ω) : ℝ^n → ℝ) x *
                  (wkpBaseCoordinateCLM
                      (n := n) (m := 1) (p := 2) (Ω := Ω) u :
                    ℝ^n → ℝ) x)))) ∧
      (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ) =ᵐ[
        domainMeasure n Ω] (g : ℝ^n → ℝ) ∧
      IsWeakDivergenceSolution
        (n := n) (Ω := Ω)
        (fun i j ↦ ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
          DerivLp n ∞ Ω)) g w := by
  classical
  let a : Fin n → Fin n → DerivLp n ∞ Ω := fun i j ↦
    ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) : DerivLp n ∞ Ω)
  let r : DerivLp n ∞ Ω := testFunctionLpTop (n := n) (Ω := Ω) ρ
  let dr : Fin n → DerivLp n ∞ Ω := fun i ↦ partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i
  let u0 : DerivLp n 2 Ω := wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) u
  let du : Fin n → DerivLp n 2 Ω := fun i ↦
    wkpCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) (singleDerivIndex (n := n) i) u
  have huDeriv (i : Fin n) :
      HasWeakDerivativeOn (n := n) Ω [i] (u0 : ℝ^n → ℝ) (du i : ℝ^n → ℝ) := by
    simpa [u0, du, wkpBaseCoordinateCLM, wkpCoordinateCLM, firstDerivIndex_one] using
      u.property.hasWeakDerivativeOn_first (by norm_num) i
  choose dq hdqWeak hdqAE using fun i ↦
    exists_weakDerivative_cutoffFluxRowLp hΩopen (A i) u0 (du i) i (huDeriv i) ρ
  let drift : DerivLp n 2 Ω := ∑ i : Fin n, ∑ j : Fin n, dr i • (a i j • du j)
  let divCorrection : DerivLp n 2 Ω := ∑ i : Fin n, dq i
  let g : DerivLp n 2 Ω := r • f - drift - divCorrection
  have hwWeak : PDE.Analysis.Variational.IsWeakSolution
      (variableCoeffForm (n := n) (Ω := Ω)
        (multiplicationCoefficientOperator (n := n) (Ω := Ω) a))
      (loadFunctional (n := n) (Ω := Ω) g) w := by
    intro v
    let v0 : DerivLp n 2 Ω := baseCoordCLM (n := n) (Ω := Ω) v
    let dv : Fin n → DerivLp n 2 Ω := fun i ↦ derivCoordCLM (n := n) (Ω := Ω) i v
    let rv : H¹₀(Ω) := cutoffH10 hΩopen ρ v
    have huRv := hu v
    change (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (a i j • du j) (derivCoordCLM (n := n) (Ω := Ω) i rv)) =
      inner ℝ f (baseCoordCLM (n := n) (Ω := Ω) rv) at huRv
    have hrvBase : baseCoordCLM (n := n) (Ω := Ω) rv = r • v0 := by
      simpa [rv, r, v0] using baseCoordCLM_cutoffH10 hΩopen ρ v
    have hrvDeriv (i : Fin n) : derivCoordCLM (n := n) (Ω := Ω) i rv = r • dv i + dr i • v0 := by
      simpa [rv, r, dr, dv, v0] using derivCoordCLM_cutoffH10 hΩopen ρ v i
    simp only [hrvBase, hrvDeriv, inner_add_right, ← inner_lpSMul_left_eq_right,
      Finset.sum_add_distrib] at huRv
    have hQ (i : Fin n) : ∑ j, inner ℝ (a i j • (dr j • u0)) (dv i) = -inner ℝ (dq i) v0 := by
      have hc (j : Fin n) : a i j • (dr j • u0) = dr j • (a i j • u0) :=
        lpSMul_top_top_two_comm _ _ _
      simp only [hc, ← sum_inner]
      exact weakDerivative_integrationByParts_H10 i _ (dq i) (hdqWeak i) v
    have hc (i j : Fin n) : a i j • (r • du j) = r • (a i j • du j) :=
      lpSMul_top_top_two_comm _ _ _
    have hwDeriv (j : Fin n) : derivCoordCLM (n := n) (Ω := Ω) j w = r • du j + dr j • u0 :=
      hwDerivCoord j
    change (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (a i j • derivCoordCLM (n := n) (Ω := Ω) j w) (dv i)) = inner ℝ g v0
    simp only [hwDeriv, MeasureTheory.Lp.add_smul, inner_add_left, Finset.sum_add_distrib,
      hQ, hc, g, inner_sub_left, drift, divCorrection, sum_inner, Finset.sum_neg_distrib]
    linarith
  have hterm : ∀ᵐ x ∂domainMeasure n Ω, ∀ i j,
      ((dr i • (a i j • du j) : DerivLp n 2 Ω) : ℝ^n → ℝ) x =
        (a i j : ℝ^n → ℝ) x * (du j : ℝ^n → ℝ) x * iteratedPartialDeriv (n := n) [i] ρ.toFun x := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    filter_upwards [partialTestFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ i,
      Lp.coeFn_lpSMul (r := 2) (a i j) (du j), Lp.coeFn_lpSMul (r := 2) (dr i) (a i j • du j)]
      with x hdx hix hox
    rw [hox, Pi.smul_apply', hix, Pi.smul_apply', hdx, smul_eq_mul, smul_eq_mul]
    ring
  have hgAE : (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
      ρ.toFun x * (f : ℝ^n → ℝ) x -
        (∑ i : Fin n, ∑ j : Fin n, (a i j : ℝ^n → ℝ) x * (du j : ℝ^n → ℝ) x *
          iteratedPartialDeriv (n := n) [i] ρ.toFun x) -
        (∑ i : Fin n, ∑ j : Fin n,
          (iteratedPartialDeriv (n := n) [j] ρ.toFun x *
              (((a i j : ℝ^n → ℝ) x * (du i : ℝ^n → ℝ) x) +
                ((((A i j : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n i) :
                  DerivLp n ∞ Ω) : ℝ^n → ℝ) x * (u0 : ℝ^n → ℝ) x)) +
            iteratedPartialDeriv (n := n) [i, j] ρ.toFun x *
              ((a i j : ℝ^n → ℝ) x * (u0 : ℝ^n → ℝ) x))) := by
    filter_upwards [Lp.coeFn_sub (r • f - drift) divCorrection, Lp.coeFn_sub (r • f) drift,
      Lp.coeFn_lpSMul (r := 2) r f, testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ,
      Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ ∑ j, dr i • (a i j • du j),
      ae_all_iff.2 fun i ↦ Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ dr i • (a i j • du j),
      hterm, Lp.coeFn_fun_finsetSum Finset.univ dq, ae_all_iff.2 hdqAE]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [show g = r • f - drift - divCorrection from rfl, h1, Pi.sub_apply, h2, Pi.sub_apply, h3,
      Pi.smul_apply', h4, smul_eq_mul, h5, h8]
    simp only [h6, h7, h9]
    rfl
  have hgSupport :
      (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] (g : ℝ^n → ℝ) := by
    filter_upwards [hgAE] with x hx
    by_cases hxK : x ∈ tsupport ρ.toFun
    · exact Set.indicator_of_mem hxK _
    have hderiv (α : List (Fin n)) : iteratedPartialDeriv (n := n) α ρ.toFun x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hxK (tsupport_iteratedPartialDeriv_subset_tsupport (n := n) α ρ.toFun h)
    rw [Set.indicator_of_notMem hxK, hx]
    simp only [hderiv, image_eq_zero_of_notMem_tsupport hxK]
    simp
  exact ⟨g, hgAE, hgSupport,
    (isWeakSolution_iff_isWeakDivergenceSolution (n := n) (Ω := Ω) hΩopen a g w).1 hwWeak⟩


end SobolevSpace.GraphSpace
