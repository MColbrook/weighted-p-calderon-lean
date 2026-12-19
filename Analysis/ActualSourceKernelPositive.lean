module
public import ActualPatchedSourceKernel
public import PhysicalKernelPositive

/-! The genuine order-positive source implies pointwise nonnegative
constructed rectangles and their patched kernel. Reuses the proved
sourceExtension_nonnegative, L2 positive-pairing and open-set continuity
lemmas. New proofs: Codex AI; actual Riesz-row
sign argument adapted with attribution from PhysicalKernelPositive. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable {D : SmoothBoundedDomain (m+1)}
variable {Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))}
variable {T : Set (Space (m+1))}

theorem ActualSourceKernelRectangle.nonnegative
    (hpos : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))), 0 ≤ F x) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        0 ≤ baseCoordCLM (Q F) x)
    (r : ActualSourceKernelRectangle D Q T) :
    ∀ x ∈ r.V, ∀ y ∈ r.U, 0 ≤ r.kernel (x,y) := by
  intro x hx
  let G := (r.sourceLp x).toLp (fun y => r.kernel (x,y))
  have hG : (G : Space (m+1) → ℝ) =ᵐ[
      SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))]
      fun y => r.kernel (x,y) := (r.sourceLp x).coeFn_toLp
  have hpair (F : DerivLp (m+1) 2 (r.U : Set (Space (m+1))))
      (hF : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1))), 0 ≤ F y) :
      0 ≤ ∫ y, G y * F y ∂SobolevSpace.domainMeasure (m+1)
        (r.U : Set (Space (m+1))) := by
    obtain ⟨f,hf,hae,hread⟩ := r.forward F
    have hsrc := sourceExtension_nonnegative
      (D.carrier : Set (Space (m+1))) (r.U : Set (Space (m+1)))
      r.U.isOpen.measurableSet r.insideU F hF
    have hp := hpos (sourceExtension (D.carrier : Set (Space (m+1)))
      (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F) hsrc
    have hfae : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1))), 0 ≤ f y := by
      filter_upwards [hae,ae_mono (domainMeasure_le r.insideV) hp] with y hy hn
      rw [hy]
      exact hn
    have hfx := continuous_nonnegative_of_ae (r.V : Set (Space (m+1)))
      r.V.isOpen f hf.continuous.continuousOn hfae x hx
    have heq : (∫ y, G y * F y ∂SobolevSpace.domainMeasure (m+1)
        (r.U : Set (Space (m+1)))) = f x :=
      (integral_congr_ae (hG.mono fun y hy => congrArg (fun t => t * F y) hy)).trans
        (by simpa only [mul_comm] using (hread x).2)
    rw [heq]
    exact hfx
  have hn := L2_nonnegative_of_positive_pairings
    (SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))) G hpair
  have hnae : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1))),
      0 ≤ r.kernel (x,y) := by
    filter_upwards [hG,hn] with y hy hz
    exact hy ▸ hz
  exact continuous_nonnegative_of_ae (r.U : Set (Space (m+1))) r.U.isOpen
    (fun y => r.kernel (x,y)) (r.smooth.prod_right_slice x).continuous.continuousOn hnae

theorem actualPatchedSourceKernel_nonnegative
    (hpos : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))), 0 ≤ F x) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        0 ≤ baseCoordCLM (Q F) x)
    (cover : ∀ q ∈ regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle D Q T, q.1 ∈ r.V ∧ q.2 ∈ r.U)
    (q : Space (m+1) × Space (m+1)) :
    0 ≤ actualPatchedSourceKernel D Q T cover q := by
  by_cases hq : q ∈ regularOffDiagonal T
  · let r := actualSourceRectangleAt D Q T cover q hq
    have hs := actualSourceRectangleAt_spec D Q T cover q hq
    rw [actualPatchedSourceKernel_eq_on_rectangle D Q T cover r hs]
    exact r.nonnegative hpos q.1 hs.1 q.2 hs.2
  · rw [actualPatchedSourceKernel_zero_outside D Q T cover q hq]

end WeightedCalderon.PhysicalExterior
