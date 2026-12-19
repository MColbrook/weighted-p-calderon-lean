module

public import NativeFormalAdjoint

/-!
# The actual formal-adjoint equation implies the full native weak equation

For an actual H1 state, the genuine distributional equation for
P_h = h² A_ij ∂ij + h b_j ∂j + c becomes the native weak equation
for −P_h. The drift is h²∑i ∂i A_ij − h b_j and the potential is −c.
Compact smooth tests are extended to every actual H10 test by proved density.
No differentiability of the unknown beyond its actual H1 graph is assumed.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def coefficientPairingLinear (u v : DerivLp n 2 Ω) : DerivLp n ∞ Ω →ₗ[ℝ] ℝ where
  toFun a := ⟪a • u, v⟫_ℝ
  map_add' a b := by rw [Lp.smul_add, inner_add_left]
  map_smul' r a := by rw [Lp.smul_assoc, real_inner_smul_left]; rfl

def nativeDivergenceDrift (h : ℝ)
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ) (j : Fin n) : DerivLp n ∞ Ω :=
  h ^ 2 • (∑ i, restrictDerivLp (subset_univ Ω) (A i j [i])) -
    h • restrictDerivLp (subset_univ Ω) (B j [])

theorem nativeDivergenceDrift_pairing (h : ℝ)
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (w : Fin n → DerivLp n 2 Ω) (v : DerivLp n 2 Ω) :
    (∑ j, ⟪nativeDivergenceDrift (Ω := Ω) h A B j • w j, v⟫_ℝ) =
      h ^ 2 * (∑ i, ∑ j, ⟪restrictDerivLp (subset_univ Ω) (A i j [i]) • w j, v⟫_ℝ) -
      h * (∑ j, ⟪restrictDerivLp (subset_univ Ω) (B j []) • w j, v⟫_ℝ) := by
  have heq (j : Fin n) :
      ⟪nativeDivergenceDrift (Ω := Ω) h A B j • w j, v⟫_ℝ =
        h ^ 2 * (∑ i, ⟪restrictDerivLp (subset_univ Ω) (A i j [i]) • w j, v⟫_ℝ) -
          h * ⟪restrictDerivLp (subset_univ Ω) (B j []) • w j, v⟫_ℝ := by
    change coefficientPairingLinear (w j) v (h ^ 2 • (∑ i, restrictDerivLp (subset_univ Ω) (A i j [i])) -
      h • restrictDerivLp (subset_univ Ω) (B j [])) = _
    rw [map_sub, map_smul, map_smul, map_sum]
    rfl
  simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

theorem interiorFullWeak_of_compact_pairings
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : H¹(Ω))
    (htest : ∀ φ : TestFunctionOn n Ω,
      (∑ i, ∑ j, ⟪a i j • wkpCoordinateCLM (singleDerivIndex n j) u,
        derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ) +
      (∑ i, ⟪b i • wkpCoordinateCLM (singleDerivIndex n i) u,
        baseCoordCLM (testFunctionToH10 φ)⟫_ℝ) +
      ⟪c • wkpBaseCoordinateCLM u, baseCoordCLM (testFunctionToH10 φ)⟫_ℝ =
        ⟪f, baseCoordCLM (testFunctionToH10 φ)⟫_ℝ) :
    IsInteriorWeakFullDivergenceSolution a b c f u := by
  refine ⟨hΩ, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply congrFun ((denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
    (interiorFullDivergenceOperator a b c u).continuous (loadFunctional f).continuous
    (funext fun φ ↦ ?_)) v
  change interiorFullDivergenceOperator a b c u (testFunctionToH10 φ) = loadFunctional f (testFunctionToH10 φ)
  simpa only [interiorFullDivergenceOperator, add_apply, ContinuousLinearMap.comp_apply,
    interiorVariableCoeffForm_apply, multiplicationCoefficientOperator_apply,
    loadFunctionalCLM_apply, loadFunctional_apply, interiorLowerOrderOperator_apply,
    inner_add_left, sum_inner, add_assoc] using htest φ

theorem domainJetRow_domain_test_base (φ : TestFunctionOn n Ω) :
    domainJetRow Ω [] φ.1 = baseCoordCLM (testFunctionToH10 φ) := by
  apply Lp.ext
  exact (domainJetRow_ae [] φ.1).trans (baseCoordCLM_testFunction_apply_ae φ).symm

theorem domainJetRow_domain_test_first (φ : TestFunctionOn n Ω) (i : Fin n) :
    domainJetRow Ω [i] φ.1 = derivCoordCLM i (testFunctionToH10 φ) := by
  apply Lp.ext
  exact (domainJetRow_ae [i] φ.1).trans (derivCoordCLM_testFunction_apply_ae i φ).symm

theorem fullWeak_of_nativeFormalAdjoint
    (hΩ : IsOpen Ω) (h : ℝ) (u : H¹(Ω))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (A : Fin n → Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hA : ∀ i j β, (A i j β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (a i j))
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (B : Fin n → List (Fin n) → DerivLp n ∞ univ)
    (hB : ∀ i β, (B i β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (b i))
    (c : DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (heq : ∀ (φ : NativeTest n), tsupport φ.toFun ⊆ Ω →
      ⟪wkpBaseCoordinateCLM u, nativeFormalAdjointRow h a ha b hb c φ⟫_ℝ =
        ⟪f, domainJetRow Ω [] φ⟫_ℝ) :
    IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j []))
      (nativeDivergenceDrift (Ω := Ω) h A B) (-c) (-f) u := by
  apply interiorFullWeak_of_compact_pairings hΩ
  intro φ
  have hv := heq φ.1 φ.property
  rw [inner_nativeFormalAdjointRow hΩ.measurableSet h u a ha A hA b hb B hB c φ.1 φ.property] at hv
  have hp : (∑ i, ∑ j,
      ⟪(h ^ 2 • restrictDerivLp (subset_univ Ω) (A i j [])) • wkpCoordinateCLM (singleDerivIndex n j) u,
        domainJetRow Ω [i] φ.1⟫_ℝ) =
      h ^ 2 * (∑ i, ∑ j,
        ⟪restrictDerivLp (subset_univ Ω) (A i j []) • wkpCoordinateCLM (singleDerivIndex n j) u,
          domainJetRow Ω [i] φ.1⟫_ℝ) := by
    simp only [Lp.smul_assoc, real_inner_smul_left, ← Finset.mul_sum]
  have hd := nativeDivergenceDrift_pairing h A B
    (fun j ↦ wkpCoordinateCLM (singleDerivIndex n j) u) (domainJetRow Ω [] φ.1)
  rw [← domainJetRow_domain_test_base φ]
  simp only [← domainJetRow_domain_test_first φ, hp, hd, Lp.neg_smul, inner_neg_left]
  linarith

end WeightedCalderon.Friedrichs
