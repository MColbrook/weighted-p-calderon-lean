module
public import ActualTransverseFourierCoordinateSlice
public import Mathlib.MeasureTheory.Integral.Prod
/-! Exact original-space energy after fixing the first coordinate.
The SAME original compact smooth complex function is transported through the
actual volume-preserving split and product association. Genuine joint squared
integrability justifies Fubini; no supplied integral or transform certificate.
Codex AI; coordinate parents by Codex AI and Mathlib
product-association/change-of-variables/Fubini proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_original_coordinate_slice_energy
    (m : ℕ) (g : Space (2+m)→ℂ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun p : Space 1×(Space 1×Space m) =>
      ‖actualProductCoordinateSlice m g p.1 p.2‖^2) volume ∧
    (∫ a : Space 1,∫ q : Space 1×Space m,
      ‖actualProductCoordinateSlice m g a q‖^2)=
      ∫ x : Space (2+m),‖g x‖^2 := by
  let E := (actualProductCoordinateSplit m).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space 1) (Space 1) (Space m))
  have hMPA : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (Space 1×Space 1)×Space m ≃ᵐ Space 1×(Space 1×Space m)) :=
    volume_preserving_prodAssoc
  have hMP : MeasurePreserving E.toHomeomorph.toMeasurableEquiv :=
    hMPA.comp (actualProductCoordinateSplit_measurePreserving m)
  have hRead (p : Space 1×(Space 1×Space m)) :
      g (E.symm p)=actualProductCoordinateSlice m g p.1 p.2 := rfl
  have hG : HasCompactSupport (fun p => g (E.symm p)) :=
    hc.comp_isClosedEmbedding E.symm.toHomeomorph.isClosedEmbedding
  have hGC : HasCompactSupport
      (fun p : Space 1×(Space 1×Space m) => ‖g (E.symm p)‖*‖g (E.symm p)‖) :=
    hG.norm.mul_right
  have hCont : Continuous
      (fun p : Space 1×(Space 1×Space m) => ‖g (E.symm p)‖^2) :=
    (hg.continuous.comp E.symm.continuous).norm.pow 2
  have hFI : Integrable
      (fun p : Space 1×(Space 1×Space m) => ‖g (E.symm p)‖^2) volume :=
    hCont.integrable_of_hasCompactSupport
      (by simpa only [pow_two] using! hGC)
  have hI : Integrable (fun p : Space 1×(Space 1×Space m) =>
      ‖actualProductCoordinateSlice m g p.1 p.2‖^2) volume := by
    simpa only [hRead] using hFI
  refine ⟨hI,?_⟩
  have hCV : (∫ x : Space (2+m),‖g (E.symm (E x))‖^2)=
      ∫ p : Space 1×(Space 1×Space m),‖g (E.symm p)‖^2 :=
    by simpa only [] using! (hMP.integral_comp'
      (fun p : Space 1×(Space 1×Space m) => ‖g (E.symm p)‖^2))
  calc
    _ = ∫ p : Space 1×(Space 1×Space m),
        ‖actualProductCoordinateSlice m g p.1 p.2‖^2 :=
      (integral_prod _ hI).symm
    _ = ∫ p : Space 1×(Space 1×Space m),‖g (E.symm p)‖^2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => congrArg (fun z : ℂ => ‖z‖^2)
        (hRead p).symm)
    _ = _ := by simpa only [E.symm_apply_apply] using hCV.symm

end WeightedCalderon.TransverseFourier
end
