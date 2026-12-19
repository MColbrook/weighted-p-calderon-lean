/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
Local-equation adaptation: Codex AI.
-/
module
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.Flux
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.WeakEquation
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder

/-! Genuine cutoff globalization of an ORIGINAL LOCAL scalar weak equation.
The actual cutoff test is proved zero off the actual room. All scalar
L2 commutator terms are constructed using native weak products and IBP.
The algebraic cutoff proof is adapted from PDEAtlas Team, Apache-2.0,
Localization/CutoffEquation/WeakEquation.lean at the pinned revision.
No global PDE or cutoff equation certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem actual_cutoff_H10_base_zero_outside_room
    (hΩ : IsOpen Ω) (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (Sroom : Set (ℝ^n)) (hρS : tsupport ρ.toFun⊆Sroom) (U : H¹₀(Ω)) :
    ∀ᵐ x ∂domainMeasure n Ω,x∉Sroom →
      baseCoordCLM (cutoffH10 hΩ ρ U) x=0 := by
  have hRead : (baseCoordCLM (cutoffH10 hΩ ρ U) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ρ.toFun x*baseCoordCLM U x := by
    rw [baseCoordCLM_cutoffH10]
    have hmul := mulLpLeft_apply_ae
      (testFunctionLpTop (n := n) (Ω := Ω) ρ) (baseCoordCLM U)
    filter_upwards [hmul,testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ]
      with x hx hρ
    simpa only [mulLpLeft_apply,hρ] using hx
  filter_upwards [hRead] with x hx hs
  rw [hx]
  have hz : ρ.toFun x=0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hs (hρS ht))
  rw [hz,zero_mul]

theorem exists_actual_local_scalar_cutoff_weak_solution
    (hΩopen : IsOpen Ω) (A : Fin n→Fin n→W^{1,∞}(Ω))
    (U : H¹₀(Ω)) (f : DerivLp n 2 Ω)
    (Sroom : Set (ℝ^n))
    (hLocal : ∀ V : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        U V=⟪f,baseCoordCLM V⟫_ℝ)
    (ρ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ^n)),ℝ))
    (hρS : tsupport ρ.toFun⊆Sroom) :
    ∃ g : DerivLp n 2 Ω,
      PDE.Analysis.Variational.IsWeakSolution
        (variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j))))
        (loadFunctional g) (cutoffH10 hΩopen ρ U) := by
  let u : H¹(Ω) := U.val
  let w : H¹₀(Ω) := cutoffH10 hΩopen ρ U
  have hwDerivCoord (j : Fin n) :
      derivCoordCLM j w=
        testFunctionLpTop (n := n) (Ω := Ω) ρ • wkpCoordinateCLM (singleDerivIndex n j) u+
        partialTestFunctionLpTop (n := n) (Ω := Ω) ρ j • wkpBaseCoordinateCLM u :=
    derivCoordCLM_cutoffH10 hΩopen ρ U j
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
    have huRv := hLocal rv (by
      dsimp only [rv]
      exact actual_cutoff_H10_base_zero_outside_room hΩopen ρ Sroom hρS v)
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
  exact ⟨g,hwWeak⟩

end WeightedCalderon.CriticalRegularity
