module

public import NativeSobolevFiniteOperator
public import NativeSobolevDensity
public import ScaledFiniteWordNorm

/-!
# Uniform scaled norm of the actual finite-word Sobolev operator

Fixed-h smooth density passes the full proved Leibniz bound to actual
Sobolev graphs. The displayed norm constant depends only on the finite
order and literal scaled coefficient-jet caps. This applies in particular
to the first-order cutoff commutator and zeroth-order forcing multiplier.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem native_finite_operator_scaled_norm {ι : Type*} [Fintype ι]
    (μ : Approximation.Mollifier n) (h : ℝ) (hh : 0 ≤ h) (k r : ℕ)
    (F : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : ι → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (δ : ι → List (Fin n)) (hδ : ∀ t, (δ t).length ≤ r)
    (K : ι → ℝ) (hK : ∀ t, 0 ≤ K t)
    (hcoeff : ∀ t β, β.length ≤ k → h ^ β.length * ‖J t β‖ ≤ K t)
    (U : WkpSpaceOn n (k + r) 2 univ) :
    scaledGraphSum h (nativeSobolevFiniteOperator h (k + r) k F hF J hJ δ
      (fun t ↦ by have ht := hδ t; omega) U) ≤
      (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k * (∑ t, K t) * scaledGraphSum h U := by
  let P := nativeSobolevFiniteOperator h (k + r) k F hF J hJ δ (fun t ↦ by have ht := hδ t; omega)
  let C := (Fintype.card (DerivIndex n k) : ℝ) * (2 : ℝ) ^ k * (∑ t, K t)
  let S : Set (WkpSpaceOn n (k + r) 2 univ) := {W | scaledGraphSum h (P W) ≤ C * scaledGraphSum h W}
  have hclosed : IsClosed S := isClosed_le
    ((continuous_scaledGraphSum h k).comp P.continuous)
    (continuous_const.mul (continuous_scaledGraphSum h (k + r)))
  have hsub : Set.range (globalTestFunctionToWkpOn (n := n) (k := k + r) (p := (2 : ENNReal)) (Ω := univ)) ⊆ S := by
    rintro W ⟨φ, rfl⟩
    change scaledGraphSum h (P _) ≤ _
    dsimp only [P]
    rw [nativeSobolevFiniteOperator_on_test, ← scaledNativeTestSum_eq_scaledGraphSum,
      ← scaledNativeTestSum_eq_scaledGraphSum]
    exact scaled_finite_word_test_bound h hh k r F hF J hJ δ hδ K hK hcoeff φ
  exact (closure_minimal hsub hclosed) (denseRange_nativeCanonicalGraph μ (k + r) U)

end WeightedCalderon.Friedrichs
