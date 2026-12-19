module
public import OriginalHolderNonlinearModel
/-! EVERY full C1alpha coefficient jet on the original closed domain has
one actual compact ambient C1 scalar representative. It is chosen before
all unknown states; actual value and first derivative match EVERY closed
point. No smooth coefficient or extension certificate is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem originalHolderCoefficient_actual_compact_C1_reading
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (a : ℝ)
    (coefficient : OriginalHolder1 D a) :
    ∃ Gamma : Space (m+1) → ℝ,
      ContDiff ℝ 1 Gamma ∧ HasCompactSupport Gamma ∧
      (∀ x : closure (D.carrier : Set (Space (m+1))),
        Gamma x=holderScalarValue _ coefficient.val.1 x) ∧
      (∀ x : closure (D.carrier : Set (Space (m+1))),fderiv ℝ Gamma x=
        ∑ i : Fin (m+1),holderScalarValue _ (coefficient.val.2 i) x •
          (EuclideanSpace.proj i : Space (m+1) →L[ℝ] ℝ)) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  exact fullHolder1_exists_actual_compact_C1_scalar (n := m+1)
    (U := (D.carrier : Set (Space (m+1)))) (hU := sourceBoundarySmoothAtlas D)
    (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a coefficient

end WeightedCalderon.HolderBanach
end
