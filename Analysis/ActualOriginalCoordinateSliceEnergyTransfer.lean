module
public import ActualOriginalCoordinateSliceEnergy
public import ActualComplexCompactTestIntegralNorm
/-! Genuine original-coordinate integration of finite energy inequalities.
All Fubini/integrability facts come from the actual compact tests and the
volume-preserving coordinate split. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_original_slice_sum_squared_estimate
    (m : ℕ) {Ω : TopologicalSpace.Opens (Space (2+m))}
    {σ : Type} [Fintype σ]
    (U : σ → TestFunction Ω ℂ (⊤ : ℕ∞))
    (V : TestFunction Ω ℂ (⊤ : ℕ∞)) (C : ℝ)
    (hb : ∀ a : Space 1,
      (∑ i : σ, ∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m (U i) a q‖^2) ≤
      C*(∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m V a q‖^2)) :
    (∑ i : σ, ‖actualComplexTestToL2 (U i)‖^2) ≤
      C*‖actualComplexTestToL2 V‖^2 := by
  classical
  have hU (i : σ) := actual_original_coordinate_slice_energy m
    (U i) (U i).contDiff (U i).hasCompactSupport
  have hV := actual_original_coordinate_slice_energy m V V.contDiff V.hasCompactSupport
  have hIU (i : σ) : Integrable
      (fun a : Space 1 => ∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m (U i) a q‖^2) volume :=
    (hU i).1.integral_prod_left
  have hIV : Integrable
      (fun a : Space 1 => C*(∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m V a q‖^2)) volume :=
    hV.1.integral_prod_left.const_mul C
  have hSum : Integrable (fun a : Space 1 =>
      ∑ i : σ, ∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m (U i) a q‖^2) volume :=
    integrable_finset_sum _ (fun i _ => hIU i)
  have hInt := integral_mono hSum hIV hb
  rw [integral_finset_sum _ (fun i _ => hIU i),integral_const_mul] at hInt
  have hReadU (i : σ) :
      (∫ a : Space 1, ∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m (U i) a q‖^2) =
      ‖actualComplexTestToL2 (U i)‖^2 :=
    (hU i).2.trans (actualComplexTestToL2_norm_sq_integral (U i)).symm
  have hReadV :
      (∫ a : Space 1, ∫ q : Space 1 × Space m,
        ‖actualProductCoordinateSlice m V a q‖^2) =
      ‖actualComplexTestToL2 V‖^2 :=
    hV.2.trans (actualComplexTestToL2_norm_sq_integral V).symm
  simpa only [hReadU,hReadV] using hInt

end WeightedCalderon.TransverseFourier
end
