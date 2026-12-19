module
public import ActualSingularAffineH1Range

/-! The intrinsic singular admissibility predicate for an actual H1 graph
is EXACTLY the manuscript's literal critical-gradient condition and finite
original tensor energy. The lower-exponent representative introduces no
extra condition. Codex AI; actual physicalLpOfL2
representative equality and pinned AE/integrability proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actual_singular_H1_admissible_iff
    (D : SmoothBoundedDomain (m+1)) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (U : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) :
    SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
        (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) ↔
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
        wkpGradientCLM U x=0) ∧
      Integrable (fun x => ⟪wkpGradientCLM U x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM U x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) := by
  let G := physicalLpOfL2 D hp2 (wkpGradientCLM U)
  have hg := coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM U)
  change SingularRecovery.IsAdmissible γ a G 0 ↔ _
  simp only [SingularRecovery.IsAdmissible,map_zero,add_zero]
  constructor
  · rintro ⟨hc,hi⟩
    refine ⟨?_,hi.congr ?_⟩
    · filter_upwards [hc,hg] with x hx hy hax
      exact hy.symm.trans (hx hax)
    · filter_upwards [hg] with x hx
      rw [hx]
  · rintro ⟨hc,hi⟩
    refine ⟨?_,hi.congr ?_⟩
    · filter_upwards [hc,hg] with x hx hy hax
      exact hy.trans (hx hax)
    · filter_upwards [hg] with x hx
      rw [hx]

end WeightedCalderon.PhysicalExterior
