module

public import UniformFamilyOrderStep

/-!
# Uniform higher interior Sobolev regularity, with the induction discharged

Every sufficiently small member of the actual coefficient family has the
same fixed-cutoff estimate. The base case is the proved Caccioppoli H1
estimate and the successor step is the actual cutoff commutator. No PDE
estimate, higher graph, inverse certificate or induction conclusion is an
input to the final theorem.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem uniformFamily_previous_zero (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (θ : NativeTest n) (hθ : tsupport θ.toFun ⊆ Ω) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n 0 2 univ) (u : H¹(Ω)),
      FamilyWeak W s (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u →
      ∃ U : WkpSpaceOn n 1 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ θ.toFun x * baseRepresentative u x) ∧
        scaledGraphSum (s : ℝ) U ≤ D * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖) := by
  obtain ⟨I, hθI⟩ := exists_interiorEstimateGeometry hΩ θ hθ
  let C := uniformFamilyH1Constant W I θ (hθI.trans I.inner_subset)
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro s G u hu
  obtain ⟨U, hU, hUnorm⟩ := uniformFamily_h1_cutoff W hΩ I θ (hθI.trans I.inner_subset) s
    (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u hu
  refine ⟨U, hU, ?_⟩
  have hf : ‖restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)‖ ≤ scaledGraphSum (s : ℝ) G :=
    (norm_restrictDerivLp_le (subset_univ Ω) _).trans (norm_base_le_scaledGraphSum s.property.1.le G)
  exact hUnorm.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) (abs_nonneg C)))

set_option maxHeartbeats 3000000 in
theorem uniformFamily_interior_all_orders (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) :
    ∀ ψ : NativeTest n, tsupport ψ.toFun ⊆ Ω →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n k 2 univ) (u : H¹(Ω)),
      FamilyWeak W s (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u →
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * baseRepresentative u x) ∧
        scaledGraphSum (s : ℝ) U ≤ C * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖) := by
  induction k with
  | zero =>
      intro ψ hψ
      exact uniformFamily_order_step W hΩ μ 0 (uniformFamily_previous_zero W hΩ) ψ hψ
  | succ k ih =>
      intro ψ hψ
      apply uniformFamily_order_step W hΩ μ (k + 1) _ ψ hψ
      intro θ hθ
      obtain ⟨D, hD, hprev⟩ := ih θ hθ
      let c : ℝ := (Fintype.card (DerivIndex n k) : ℝ)
      refine ⟨D * (c + 1), mul_nonneg hD (by dsimp only [c]; positivity), ?_⟩
      intro s G u hu
      let Glo := lowerOrderCLM (Nat.le_succ k) G
      have hbase : wkpBaseCoordinateCLM Glo = wkpBaseCoordinateCLM G := wkpBaseCoordinateCLM_lowerOrderCLM _ _
      obtain ⟨U, hU, hUnorm⟩ := hprev s Glo u (by simpa only [hbase] using hu)
      refine ⟨U, hU, ?_⟩
      have hlo : scaledGraphSum (s : ℝ) Glo ≤ c * scaledGraphSum (s : ℝ) G :=
        scaledGraphSum_lowerOrder_le s.property.1.le (Nat.le_succ k) G
      have hc : 0 ≤ c := Nat.cast_nonneg _
      have hg : 0 ≤ scaledGraphSum (s : ℝ) G := scaledGraphSum_nonneg s.property.1.le G
      have hu0 : 0 ≤ ‖wkpBaseCoordinateCLM u‖ := norm_nonneg _
      have hR : scaledGraphSum (s : ℝ) Glo + ‖wkpBaseCoordinateCLM u‖ ≤
          (c + 1) * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖) := by
        have hprod := mul_nonneg hc hu0
        nlinarith only [hlo, hg, hprod]
      calc
        _ ≤ D * (scaledGraphSum (s : ℝ) Glo + ‖wkpBaseCoordinateCLM u‖) := hUnorm
        _ ≤ D * ((c + 1) * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖)) :=
          mul_le_mul_of_nonneg_left hR hD
        _ = _ := by ring

end WeightedCalderon.Friedrichs
