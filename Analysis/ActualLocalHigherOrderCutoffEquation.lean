/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
Local-equation adaptation: Codex AI.
-/
module
public import ActualLocalScalarCutoffEquation
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderBounds
/-! Actual higher-order cutoff forcing from the ORIGINAL LOCAL weak law.
The explicit native commutator construction is adapted from the pinned
PDEAtlas HigherOrderCutoffEquation and CutoffEquation/WeakEquation proofs.
Only the real supported cutoff test is used. No global PDE or higher
regularity conclusion is supplied as a hypothesis. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open PDE (iteratedPartialDeriv)
open MeasureTheory Set Function ENNReal TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.CompactSupportLocalization
open scoped Sobolev Distributions BigOperators Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (ℝ^n)}

private theorem actual_local_scalar_cutoff_core
    (hΩopen : IsOpen Ω)
    (A : Fin n → Fin n → W^{1,∞}(Ω))
    (u : H¹(Ω))
    (f : DerivLp n 2 Ω)
    (Sroom : Set (ℝ^n))
    (hu : ∀ v : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉Sroom → baseCoordCLM v x=0) →
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ (wkpBaseCoordinateCLM (A i j) •
          wkpCoordinateCLM (singleDerivIndex n j) u) (derivCoordCLM i v)) =
        inner ℝ f (baseCoordCLM v))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom)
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
    have huRv := hu rv (actual_cutoff_H10_base_zero_outside_room hΩopen ρ Sroom hρS v)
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

private def higherCutoffForcing
    (k : ℕ)
    (A : Fin n → Fin n → W^{k + 1,∞}(Ω))
    (F : W^{k,2}(Ω))
    (U : W^{k + 1,2}(Ω))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) :
    ℝ^n → ℝ := by
  let Ak : Fin n → Fin n → W^{k,∞}(Ω) := fun i j ↦
    lowerOrderCLM
      (n := n) (p := ∞) (Ω := Ω) (by omega) (A i j)
  let Uk : W^{k,2}(Ω) :=
    lowerOrderCLM
      (n := n) (p := 2) (Ω := Ω) (by omega) U
  let DUk (ell : Fin n) : W^{k,2}(Ω) :=
    derivativeWordCLM
      (n := n) (m := k + 1) (r := k) (p := 2) (Ω := Ω)
      [ell] (by simp [Nat.add_comm]) U
  let DAk (i j ell : Fin n) : W^{k,∞}(Ω) :=
    derivativeWordCLM
      (n := n) (m := k + 1) (r := k) (p := ∞) (Ω := Ω)
      [ell] (by simp [Nat.add_comm]) (A i j)
  let f : ℝ^n → ℝ :=
    ((F : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
      DerivLp n 2 Ω)
  let aval (i j : Fin n) : ℝ^n → ℝ :=
    ((Ak i j : WkpAmbientOn n k ∞ Ω) (baseIndex n k) :
      DerivLp n ∞ Ω)
  let duval (ell : Fin n) : ℝ^n → ℝ :=
    ((DUk ell : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
      DerivLp n 2 Ω)
  let daval (i j : Fin n) : ℝ^n → ℝ :=
    ((DAk i j i : WkpAmbientOn n k ∞ Ω) (baseIndex n k) :
      DerivLp n ∞ Ω)
  let uval : ℝ^n → ℝ :=
    ((Uk : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
      DerivLp n 2 Ω)
  exact fun x ↦
    ρ.toFun x * f x -
      (∑ i : Fin n, ∑ j : Fin n,
        aval i j x * duval j x *
          iteratedPartialDeriv (n := n) [i] ρ.toFun x) -
      (∑ i : Fin n, ∑ j : Fin n,
        (iteratedPartialDeriv (n := n) [j] ρ.toFun x *
            (aval i j x * duval i x + daval i j x * uval x) +
          iteratedPartialDeriv (n := n) [i, j] ρ.toFun x *
            (aval i j x * uval x)))

/-- Upgrade an already-localized `L²` cutoff equation to its exact
`W^{k,2}` commutator forcing. -/
private theorem exists_localized_weakDivergenceSolution_higher_core
    (k : ℕ) (hk : 0 < k)
    (hΩopen : IsOpen Ω)
    (A : Fin n → Fin n → W^{k + 1,∞}(Ω))
    (F : W^{k,2}(Ω))
    (U : W^{k + 1,2}(Ω))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (w : H¹₀(Ω))
    (hw :
      ((baseCoordCLM (n := n) (Ω := Ω) w :
          ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
        ρ.toFun x *
          (((U : WkpAmbientOn n (k + 1) 2 Ω) (baseIndex n (k + 1)) :
            DerivLp n 2 Ω) : ℝ^n → ℝ) x))
    (g : DerivLp n 2 Ω)
    (hg :
      (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
        higherCutoffForcing k A F U ρ)
    (hgSupport :
      (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ)
        =ᵐ[domainMeasure n Ω] (g : ℝ^n → ℝ))
    (hgw : IsWeakDivergenceSolution
      (n := n) (Ω := Ω)
      (fun i j ↦
        ((lowerOrderCLM
            (n := n) (k := 1) (m := k + 1) (p := ∞) (Ω := Ω)
            (by omega) (A i j) :
              WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
                DerivLp n ∞ Ω))
      g w) :
    ∃ w : H¹₀(Ω),
      ((baseCoordCLM (n := n) (Ω := Ω) w :
          ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
        ρ.toFun x *
          (((U : WkpAmbientOn n (k + 1) 2 Ω) (baseIndex n (k + 1)) :
            DerivLp n 2 Ω) : ℝ^n → ℝ) x) ∧
      ∃ G : W^{k,2}(Ω),
        (tsupport ρ.toFun).indicator
            ((((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
              DerivLp n 2 Ω) : ℝ^n → ℝ)) =ᵐ[domainMeasure n Ω]
          ((((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
            DerivLp n 2 Ω) : ℝ^n → ℝ)) ∧
        IsWeakDivergenceSolution
          (n := n) (Ω := Ω)
          (fun i j ↦
            ((A i j : WkpAmbientOn n (k + 1) ∞ Ω)
              (baseIndex n (k + 1)) : DerivLp n ∞ Ω))
          ((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
            DerivLp n 2 Ω)
          w := by
  classical
  let Ak (i j : Fin n) : W^{k,∞}(Ω) := lowerOrderCLM (n := n) (p := ∞) (Ω := Ω) (by omega) (A i j)
  let Uk : W^{k,2}(Ω) := lowerOrderCLM (n := n) (p := 2) (Ω := Ω) (by omega) U
  let DUk (l : Fin n) : W^{k,2}(Ω) := derivativeWordCLM (n := n) (m := k + 1) (r := k) (p := 2)
    (Ω := Ω) [l] (by simp [Nat.add_comm]) U
  let DAk (i j l : Fin n) : W^{k,∞}(Ω) := derivativeWordCLM (n := n) (m := k + 1) (r := k)
    (p := ∞) (Ω := Ω) [l] (by simp [Nat.add_comm]) (A i j)
  let P := wkTopProduct (n := n) (Ω := Ω) hk hΩopen
  let M := higherOrderCutoffCLM (n := n) (Ω := Ω) hk hΩopen
  have hP := wkTopProduct_base_ae (n := n) (Ω := Ω) hk hΩopen
  have hM := higherOrderCutoffCLM_base_ae (n := n) (k := k) (Ω := Ω) hk hΩopen
  have hD (ψ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) (i : Fin n) :
      (_root_.TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) ψ :
        𝓓((⊤ : Opens (ℝ^n)), ℝ)).toFun = fun x ↦ iteratedPartialDeriv (n := n) [i] ψ.toFun x := by
    funext x
    change (_root_.TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) ψ :
      𝓓((⊤ : Opens (ℝ^n)), ℝ)) x = _
    rw [_root_.TestFunction.lineDerivCLM_apply_of_le (by simp),
      (ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    rfl
  let dρ (i : Fin n) : 𝓓((⊤ : Opens (ℝ^n)), ℝ) :=
    _root_.TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) ρ
  let drift (i j : Fin n) : W^{k,2}(Ω) := M (dρ i) (P (Ak i j) (DUk j))
  let corr (i j : Fin n) : W^{k,2}(Ω) := M (dρ j) (P (Ak i j) (DUk i) + P (DAk i j i) Uk) +
    M (_root_.TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) (dρ j)) (P (Ak i j) Uk)
  let G : W^{k,2}(Ω) := M ρ F - ∑ i, ∑ j, drift i j - ∑ i, ∑ j, corr i j
  have hsum (T : Fin n → Fin n → W^{k,2}(Ω)) : ∀ᵐ x ∂domainMeasure n Ω,
      baseRepresentative (∑ i, ∑ j, T i j) x = ∑ i, ∑ j, baseRepresentative (T i j) x := by
    filter_upwards [baseRepresentative_sum_ae fun i ↦ ∑ j, T i j, ae_all_iff.2 fun i ↦
      baseRepresentative_sum_ae (T i)] with x hx hxi
    rw [hx]
    exact Finset.sum_congr rfl fun i _ ↦ hxi i
  have hdrift : ∀ᵐ x ∂domainMeasure n Ω, ∀ i j, baseRepresentative (drift i j) x =
      baseRepresentative (Ak i j) x * baseRepresentative (DUk j) x *
        iteratedPartialDeriv (n := n) [i] ρ.toFun x := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    filter_upwards [hM (dρ i) _, hP (Ak i j) (DUk j)] with x h1 h2
    rw [h1, h2, hD]
    ring
  have hcorr : ∀ᵐ x ∂domainMeasure n Ω, ∀ i j, baseRepresentative (corr i j) x =
      iteratedPartialDeriv (n := n) [j] ρ.toFun x * (baseRepresentative (Ak i j) x *
        baseRepresentative (DUk i) x + baseRepresentative (DAk i j i) x * baseRepresentative Uk x) +
      iteratedPartialDeriv (n := n) [i, j] ρ.toFun x *
        (baseRepresentative (Ak i j) x * baseRepresentative Uk x) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    filter_upwards [baseRepresentative_add_ae _ _, hM (dρ j) _, hM _ _,
      baseRepresentative_add_ae (P (Ak i j) (DUk i)) _, hP (Ak i j) (DUk i), hP (DAk i j i) Uk,
      hP (Ak i j) Uk] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, h7, hD, hD, hD]
    rfl
  have hGg : baseRepresentative G =ᵐ[domainMeasure n Ω] g := by
    refine Filter.EventuallyEq.trans ?_ hg.symm
    filter_upwards [baseRepresentative_sub_ae (M ρ F - _) _, baseRepresentative_sub_ae (M ρ F) _,
      hM ρ F, hsum drift, hsum corr, hdrift, hcorr]
      with x hsub hsub' hMF hdriftSum hcorrSum hdriftx hcorrx
    rw [hsub, hsub', hMF, hdriftSum, hcorrSum]
    simp only [hdriftx, hcorrx]
    rfl
  refine ⟨w, hw, G, hGg.indicator.trans (hgSupport.trans hGg.symm), ?_⟩
  rw [show ((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω) = g from Lp.ext hGg]
  simpa using hgw

/--
For positive `k`, cutoff localization sends coefficients and a zero-trace
solution of order `k + 1`, together with forcing of order `k`, to a supported
`W^{k,2}` commutator forcing satisfying the localized weak equation.
-/
theorem exists_actual_localized_weakDivergenceSolution_higher
    (k : ℕ) (hk : 0 < k)
    (hΩopen : IsOpen Ω)
    (A : Fin n → Fin n → W^{k + 1,∞}(Ω))
    (F : W^{k,2}(Ω))
    (U : W^{k + 1,2}(Ω))
    (htrace0 :
      lowerOrderCLM
          (n := n) (p := 2) (Ω := Ω) (by omega) U ∈
        (h10SubmoduleOn (n := n) (Ω := Ω)).toSubmodule)
    (Sroom : Set (ℝ^n))
    (hu : ∀ V : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (n := n) (p := 2) (Ω := Ω) (by omega) U,htrace0⟩ V =
        inner ℝ (wkpBaseCoordinateCLM F) (baseCoordCLM V))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom) :
    ∃ w : H¹₀(Ω),
      ((baseCoordCLM (n := n) (Ω := Ω) w :
          ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦
        ρ.toFun x *
          (((U : WkpAmbientOn n (k + 1) 2 Ω) (baseIndex n (k + 1)) :
            DerivLp n 2 Ω) : ℝ^n → ℝ) x) ∧
      ∃ G : W^{k,2}(Ω),
        (tsupport ρ.toFun).indicator
            ((((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
              DerivLp n 2 Ω) : ℝ^n → ℝ)) =ᵐ[domainMeasure n Ω]
          ((((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
            DerivLp n 2 Ω) : ℝ^n → ℝ)) ∧
        IsWeakDivergenceSolution
          (n := n) (Ω := Ω)
          (fun i j ↦
            ((A i j : WkpAmbientOn n (k + 1) ∞ Ω)
              (baseIndex n (k + 1)) : DerivLp n ∞ Ω))
          ((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) :
            DerivLp n 2 Ω)
          w := by
  let A1 (i j : Fin n) : W^{1,∞}(Ω) :=
    lowerOrderCLM (n := n) (p := ∞) (Ω := Ω) (by omega) (A i j)
  let u : H¹₀(Ω) :=
    ⟨lowerOrderCLM (n := n) (p := 2) (Ω := Ω) (by omega) U,htrace0⟩
  let w : H¹₀(Ω) := cutoffH10 hΩopen ρ u
  have hw : (baseCoordCLM w : ℝ^n→ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ρ.toFun x*baseCoordCLM u x :=
    baseCoordCLM_eq_cutoff_mul_ae ρ (baseCoordCLM u) w
      (baseCoordCLM_cutoffH10 hΩopen ρ u)
  obtain ⟨g,hg,hgSupport,hgw⟩ := actual_local_scalar_cutoff_core
    hΩopen A1 u.val (wkpBaseCoordinateCLM F) Sroom
    (by
      intro V hV
      simpa only [A1,u,variableCoeffForm_apply,wkpBaseCoordinateCLM_apply,
        lowerOrderCLM_apply,DerivIndex.castOrder_baseIndex] using! hu V hV)
    ρ hρS w (derivCoordCLM_cutoffH10 hΩopen ρ u)
  exact exists_localized_weakDivergenceSolution_higher_core
    k hk hΩopen A F U ρ w (by simpa [u] using hw) g
    (by simpa [higherCutoffForcing,A1,u,derivIndexOfList_singleton] using hg)
    hgSupport (by simpa [A1] using hgw)

end WeightedCalderon.CriticalRegularity
