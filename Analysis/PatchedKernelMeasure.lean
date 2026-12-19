module

public import PhysicalPatchedKernel

/-! Measurability and exact diagonal value of the genuinely patched
physical kernel. Strong off-diagonal smoothness and its actual zero
extension prove global measurability; no pole integrability is inferred.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal regularOffDiagonal_isOpen)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (S : DerivLp (m+1) 2 (Ω : Set (Space (m+1))) →L[ℝ] H¹((Ω : Set (Space (m+1)))))
    (R : Set (Space (m+1)))
    (cover : ∀ q ∈ regularOffDiagonal R,
      ∃ r : PhysicalKernelRectangle Ω p γ a S R, q.1 ∈ r.V ∧ q.2 ∈ r.U)
local notation "G" => physicalPatchedKernel Ω p γ a S R cover

 theorem physicalPatchedKernel_zero_outside (q : Space (m+1) × Space (m+1))
    (hq : q ∉ regularOffDiagonal R) : G q = 0 := by
  unfold physicalPatchedKernel
  rw [dite_eq_right hq]

 theorem physicalPatchedKernel_diagonal (x : Space (m+1)) : G (x,x) = 0 :=
  physicalPatchedKernel_zero_outside Ω p γ a S R cover (x,x) (by simp [regularOffDiagonal])

 theorem physicalPatchedKernel_symmetric_all (x y : Space (m+1)) : G (x,y) = G (y,x) := by
  by_cases hq : (x,y) ∈ regularOffDiagonal R
  · exact physicalPatchedKernel_symmetric Ω p γ a S R cover x y hq.1 hq.2.1 hq.2.2
  · have hs : (y,x) ∉ regularOffDiagonal R := fun h => hq ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [physicalPatchedKernel_zero_outside Ω p γ a S R cover (x,y) hq,
      physicalPatchedKernel_zero_outside Ω p γ a S R cover (y,x) hs]

 theorem physicalPatchedKernel_measurable (hR : IsOpen R) : Measurable G := by
  classical
  have hO := regularOffDiagonal_isOpen R hR
  have heq : (regularOffDiagonal R).piecewise G (fun _ => 0) = G := by
    funext q
    by_cases hq : q ∈ regularOffDiagonal R
    · exact piecewise_eq_of_mem _ _ _ hq
    · rw [piecewise_eq_of_notMem _ _ _ hq,
        physicalPatchedKernel_zero_outside Ω p γ a S R cover q hq]
  rw [← heq]
  exact (physicalPatchedKernel_contDiffOn Ω p γ a S R cover).continuousOn.measurable_piecewise
    continuousOn_const hO.measurableSet

 theorem physicalPatchedKernel_column_measurable (hR : IsOpen R) (x : Space (m+1)) :
    Measurable (fun y => G (x,y)) :=
  (physicalPatchedKernel_measurable Ω p γ a S R cover hR).comp (measurable_const.prodMk measurable_id)

end WeightedCalderon.GreenSource
end
