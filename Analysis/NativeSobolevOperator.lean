module

public import NativeWordEquation
public import PDE.Spaces.Sobolev.Calculus.Product.HigherOrderOperator
public import PDE.Spaces.Sobolev.Calculus.Slicing.HigherOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ZeroOrder
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors

/-!
# The genuine finite-word operator on actual whole-space Sobolev graphs

Each coefficient graph is built from its actual smooth function and true
L-infinity derivative classes. Multipliers and derivative extraction are
proved bounded linear maps, including order zero. The resulting operator
agrees with the genuine compact-test differential operator.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

def nativeCoefficientGraph (k : ℕ) (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (J : List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ β, (J β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β a) : WkpSpaceOn n k ∞ univ :=
  mkWkpSpaceOnOfContDiffMemLp a ha (fun d ↦ (Lp.memLp (J d.toList)).ae_eq (hJ d.toList))

theorem nativeCoefficientGraph_base (k : ℕ) (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (J : List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ β, (J β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β a) :
    wkpBaseCoordinateCLM (nativeCoefficientGraph k a ha J hJ) = J [] := by
  apply Lp.ext
  have hb := mkWkpSpaceOnOfContDiffMemLp_apply_ae a ha
    (fun d : DerivIndex n k ↦ (Lp.memLp (J d.toList)).ae_eq (hJ d.toList)) (baseIndex n k)
  simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hb
  exact hb.trans (hJ []).symm

def nativeSobolevMultiplier : (k : ℕ) → WkpSpaceOn n k ∞ univ →
    WkpSpaceOn n k 2 univ →L[ℝ] WkpSpaceOn n k 2 univ
  | 0, A => (lpEquivZeroOrder (n := n) (p := (2 : ENNReal)) (Ω := univ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((mulLpLeft (wkpBaseCoordinateCLM A)).comp wkpBaseCoordinateCLM)
  | k + 1, A => wkTopMultiplierCLM (Nat.zero_lt_succ k) isOpen_univ A

theorem nativeSobolevMultiplier_base (k : ℕ) (A : WkpSpaceOn n k ∞ univ)
    (U : WkpSpaceOn n k 2 univ) :
    wkpBaseCoordinateCLM (nativeSobolevMultiplier k A U) =
      wkpBaseCoordinateCLM A • wkpBaseCoordinateCLM U := by
  cases k with
  | zero => rfl
  | succ k =>
    apply Lp.ext
    have hb := wkTopProduct_base_ae (Nat.zero_lt_succ k) isOpen_univ A U
    exact hb.trans (mulLpLeft_apply_ae (wkpBaseCoordinateCLM A) (wkpBaseCoordinateCLM U)).symm

theorem nativeCanonicalGraph_base (k : ℕ) (φ : NativeTest n) :
    wkpBaseCoordinateCLM (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ) =
      nativeTestJetLinear [] φ := by
  apply Lp.ext
  have hb := globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ) φ (baseIndex n k)
  simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hb
  rw [nativeTestJetLinear_eq]
  exact hb.trans (testJetLp_ae (asGlobalTest φ) []).symm

theorem nativeDerivativeCanonical_base {m k : ℕ} (δ : List (Fin n)) (hδ : δ.length + k ≤ m)
    (φ : NativeTest n) :
    wkpBaseCoordinateCLM (derivativeWordCLM (n := n) (m := m) (r := k) (p := (2 : ENNReal)) (Ω := univ) δ hδ
      (globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ENNReal)) (Ω := univ) φ)) =
        nativeTestJetLinear δ φ := by
  apply Lp.ext
  change baseRepresentative (derivativeWordCLM (n := n) (m := m) (r := k) (p := (2 : ENNReal)) (Ω := univ) δ hδ
    (globalTestFunctionToWkpOn (n := n) (k := m) (p := (2 : ENNReal)) (Ω := univ) φ)) =ᵐ[_] _
  rw [baseRepresentative_derivativeWordCLM]
  have hb := globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := m) (p := (2 : ENNReal)) (Ω := univ) φ
    (derivIndexOfList δ (by omega))
  rw [nativeTestJetLinear_eq]
  filter_upwards [hb, testJetLp_ae (asGlobalTest φ) δ] with x hx hy
  rw [hx, hy]
  exact congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth φ.contDiff
    (derivIndexOfList_toList_perm δ (by omega))) x

def nativeSobolevWordOperator {ι : Type*} [Fintype ι]
    (h : ℝ) (k : ℕ) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (hδ : ∀ t, (δ t).length ≤ 2) :
    WkpSpaceOn n (k + 2) 2 univ →L[ℝ] WkpSpaceOn n k 2 univ :=
  ∑ t, h ^ (δ t).length •
    (nativeSobolevMultiplier k (nativeCoefficientGraph k (F t) (hF t) (J t) (hJ t))).comp
      (derivativeWordCLM (n := n) (m := k + 2) (r := k) (p := (2 : ENNReal)) (Ω := univ)
        (δ t) (by have ht := hδ t; omega))

theorem nativeSobolevWordOperator_on_test {ι : Type*} [Fintype ι]
    (h : ℝ) (k : ℕ) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (hδ : ∀ t, (δ t).length ≤ 2) (φ : NativeTest n) :
    nativeSobolevWordOperator h k F hF J hJ δ hδ
      (globalTestFunctionToWkpOn (n := n) (k := k + 2) (p := (2 : ENNReal)) (Ω := univ) φ) =
        globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := univ)
          (nativeWordOperatorLinear h F hF δ φ) := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [nativeCanonicalGraph_base, nativeWordOperator_base h F hF J hJ δ]
  simp only [nativeSobolevWordOperator, ContinuousLinearMap.sum_apply, map_sum,
    ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.comp_apply,
    nativeSobolevMultiplier_base, nativeCoefficientGraph_base, nativeDerivativeCanonical_base]

end WeightedCalderon.Friedrichs
