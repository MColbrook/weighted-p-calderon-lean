module
public import ActualLocalScaledSobolevBanach
/-! The SAME L2 solution operator has a genuine bounded local Hh
Sobolev readout operator. Existence/estimate of readings is supplied
by the actual local regularity theorem; graph base uniqueness derives
linearity. No new solution or unrelated inverse is substituted.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_scaled_Sobolev_operator_of_L2_readings
    {n a b : ℕ} (Ω V : Set (ℝ^n)) (hV : IsOpen V)
    (h : ℝ) [Fact (0<h)] (R0 : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 V)
    (C : ℝ) (hC : 0 ≤ C)
    (hRead : ∀ F : WkpSpaceOn n a 2 Ω,∃ U : WkpSpaceOn n b 2 V,
      wkpBaseCoordinateCLM U=R0 (wkpBaseCoordinateCLM F) ∧
      localScaledHilbertNorm h U ≤ C*localScaledHilbertNorm h F) :
    ∃ Q : ActualLocalScaledSobolev (m:=a) Ω h →L[ℝ]
      ActualLocalScaledSobolev (m:=b) V h,
      ‖Q‖ ≤ C ∧ ∀ F : ActualLocalScaledSobolev (m:=a) Ω h,
        wkpBaseCoordinateCLM (show WkpSpaceOn n b 2 V from Q F)=
          R0 (wkpBaseCoordinateCLM (show WkpSpaceOn n a 2 Ω from F)) := by
  let g (F : ActualLocalScaledSobolev (m:=a) Ω h) :
      ActualLocalScaledSobolev (m:=b) V h := Classical.choose (hRead F)
  have hg (F : ActualLocalScaledSobolev (m:=a) Ω h) :
      wkpBaseCoordinateCLM (g F)=R0 (wkpBaseCoordinateCLM F) :=
    (Classical.choose_spec (hRead F)).1
  let q : ActualLocalScaledSobolev (m:=a) Ω h →ₗ[ℝ]
      ActualLocalScaledSobolev (m:=b) V h :=
    { toFun := g
      map_add' := by
        intro F G
        apply wkpBaseCoordinateCLM_injective hV
        simp only [map_add,hg]
      map_smul' := by
        intro c F
        apply wkpBaseCoordinateCLM_injective hV
        simp only [map_smul,hg,RingHom.id_apply] }
  have hNorm (F : ActualLocalScaledSobolev (m:=a) Ω h) :
      ‖q F‖ ≤ C*‖F‖ := by
    rw [actual_local_scaled_sobolev_norm V h,
      actual_local_scaled_sobolev_norm Ω h]
    exact (Classical.choose_spec (hRead F)).2
  refine ⟨q.mkContinuous C hNorm,?_,?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ hC hNorm
  · intro F
    exact hg F

end WeightedCalderon.Friedrichs
end
