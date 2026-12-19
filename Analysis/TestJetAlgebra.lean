module

public import GeneralScaledLeibniz

/-!
# Actual linear differential operators on compact smooth tests

The L2 jet map is extracted from PDEAtlas's genuine linear Sobolev graph
embedding. The finite-word operator acts by actual derivatives and actual
smooth coefficient multiplication. It introduces no solver assumption.
Author: Codex AI; reused Sobolev embedding and
classical calculus: PDEAtlas Team and Mathlib, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

abbrev NativeTest (n : ℕ) := 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)

def asGlobalTest (φ : NativeTest n) : GlobalTest n := ⟨φ, subset_univ _⟩

def nativeTestJetLinear (α : List (Fin n)) : NativeTest n →ₗ[ℝ] L2Row n :=
  (wkpCoordinateCLM (n := n) (p := (2 : ENNReal)) (Ω := univ)
    (derivIndexOfList α (le_refl α.length))).toLinearMap.comp
      (globalTestFunctionToWkpOnLinear (n := n) (k := α.length) (p := (2 : ENNReal)) (Ω := univ))

theorem nativeTestJetLinear_eq (α : List (Fin n)) (φ : NativeTest n) :
    nativeTestJetLinear α φ = testJetLp (asGlobalTest φ) α := by
  apply Lp.ext
  filter_upwards [globalTestFunctionToWkpOn_coordinate_ae
    (n := n) (k := α.length) (p := (2 : ENNReal)) (Ω := univ) φ
    (derivIndexOfList α (le_refl α.length)), testJetLp_ae (asGlobalTest φ) α] with x hx hy
  change ((globalTestFunctionToWkpOn (n := n) (k := α.length) (p := (2 : ENNReal)) (Ω := univ) φ :
    WkpAmbientOn n α.length 2 univ) (derivIndexOfList α (le_refl α.length)) : EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hx, hy]
  exact congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth φ.contDiff
    (derivIndexOfList_toList_perm α (le_refl α.length))) x

def derivativeTestLinear (δ : List (Fin n)) : NativeTest n →ₗ[ℝ] NativeTest n where
  toFun φ := (jetTest (asGlobalTest φ) δ).1
  map_add' φ ψ := by
    ext x
    exact congrFun (PDE.iteratedPartialDeriv_add_of_contDiff δ
      (φ.contDiff.of_le (by exact_mod_cast le_top))
      (ψ.contDiff.of_le (by exact_mod_cast le_top))) x
  map_smul' c φ := by
    ext x
    exact congrFun (PDE.iteratedPartialDeriv_const_smul c δ φ.toFun) x

theorem nativeTestJetLinear_derivative (α δ : List (Fin n)) (φ : NativeTest n) :
    nativeTestJetLinear α (derivativeTestLinear δ φ) = nativeTestJetLinear (α ++ δ) φ := by
  rw [nativeTestJetLinear_eq, nativeTestJetLinear_eq]
  exact testJetLp_jetTest (asGlobalTest φ) δ α

def coefficientMultiplierLinear (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) : NativeTest n →ₗ[ℝ] NativeTest n where
  toFun φ := (coefficientProductTest a ha (asGlobalTest φ)).1
  map_add' φ ψ := by ext x; change a x * (φ x + ψ x) = a x * φ x + a x * ψ x; ring
  map_smul' c φ := by ext x; change a x * (c * φ x) = c * (a x * φ x); ring

def nativeWordOperatorLinear {ι : Type*} [Fintype ι] (h : ℝ)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (δ : ι → List (Fin n)) : NativeTest n →ₗ[ℝ] NativeTest n :=
  ∑ i, h ^ (δ i).length • (coefficientMultiplierLinear (a i) (ha i)).comp (derivativeTestLinear (δ i))

def nativeTestEvaluationLinear (x : EuclideanSpace ℝ (Fin n)) : NativeTest n →ₗ[ℝ] ℝ where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem nativeWordOperatorLinear_apply {ι : Type*} [Fintype ι] (h : ℝ)
    (a : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (δ : ι → List (Fin n)) (φ : NativeTest n) (x : EuclideanSpace ℝ (Fin n)) :
    nativeWordOperatorLinear h a ha δ φ x =
      ∑ i, h ^ (δ i).length * a i x * PDE.iteratedPartialDeriv (δ i) φ.toFun x := by
  change nativeTestEvaluationLinear x (nativeWordOperatorLinear h a ha δ φ) = _
  unfold nativeWordOperatorLinear
  rw [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.smul_apply, map_smul]
  change h ^ (δ i).length * (a i x * PDE.iteratedPartialDeriv (δ i) φ.toFun x) = _
  ring

end WeightedCalderon.Friedrichs
