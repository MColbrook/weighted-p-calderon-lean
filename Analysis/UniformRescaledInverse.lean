module

public import UniformL2Regularity
public import RescaledSobolevLift

/-!
# The actual uniformly bounded rescaled higher Sobolev inverse

The high graph bound is the proved L2-to-interior theorem, rather than a
regularity premise. The bounded linear graph lift preserves precisely
the original localized L2 solution after inverse dilation. The dimensional
scaling factors cancel, leaving the true C/h operator bound.
Author: Codex AI. Bounded graph lift and exact
rescaling reused from Codex AI's RescaledSobolevLift.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.SobolevLift WeightedCalderon.Semiclassical

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_uniformFamily_rescaled_inverse (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω)
    (CI : ℝ) (hCI : 0 ≤ CI)
    (R : SmallParameter W.radius → (DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω))
    (hRnorm : ∀ s, ‖R s‖ ≤ CI / (s : ℝ))
    (hReq : ∀ s f, FamilyAdjointEquation W s (R s f) f) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ s : SmallParameter W.radius,
      ∃ Rhat : WkpSpaceOn n k 2 univ →L[ℝ] WkpSpaceOn n (k + 2) 2 univ,
        wkpBaseCoordinateCLM.comp Rhat =
          rescaledBaseOperator s.property.1 (nativeLocalizedL2Operator hΩ.measurableSet ψ (R s)) ∧
        ‖Rhat‖ ≤ CH / (s : ℝ) ∧
        ∀ F : WkpSpaceOn n k 2 univ,
          wkpBaseCoordinateCLM
            (dilationWkpCLM (by norm_num) (s : ℝ)⁻¹ (inv_ne_zero s.property.1.ne') (Rhat F)) =
              nativeLocalizedL2Operator hΩ.measurableSet ψ (R s)
                (dilationWkpCLM (by norm_num) (s : ℝ)⁻¹ (inv_ne_zero s.property.1.ne') F) := by
  obtain ⟨C, hC, hreg⟩ := uniformFamily_L2_inverse_graph_bound W hΩ μ k ψ hψ CI hCI R hRnorm hReq
  refine ⟨C * (Fintype.card (DerivIndex n k) : ℝ), mul_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro s
  obtain ⟨Rhat, hbase, hnorm, hinverse⟩ := exists_rescaledSobolevLift_of_scaled_graph_bound s.property.1
    (nativeLocalizedL2Operator hΩ.measurableSet ψ (R s)) (C / (s : ℝ))
    (div_nonneg hC s.property.1.le) (by
      intro F
      obtain ⟨U, hU, hUnorm⟩ := hreg s F
      exact ⟨U, hU, by simpa only [scaledGraphSum_univ_eq] using hUnorm⟩)
  exact ⟨Rhat, hbase, hnorm.trans_eq (by ring), hinverse⟩

end WeightedCalderon.Friedrichs
