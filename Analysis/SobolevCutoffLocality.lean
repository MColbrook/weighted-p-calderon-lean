module
public import CompactScalarSobolevMultiplier
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import SupportedExteriorSobolev

/-! Multiplication by an actual smooth compact cutoff equal to one on an
open window fixes the ENTIRE weak H1 graph on that window. The derivative
coordinates follow from actual weak-derivative uniqueness, rather than a
supplied derivative formula. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem restrict_scalarMultiplier_eq
    (O W : Opens (ℝ^n)) (hWO : (W : Set (ℝ^n)) ⊆ O)
    (χ : ℝ^n → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχone : EqOn χ (fun _ => 1) (W : Set (ℝ^n)))
    (u : HkSpaceOn n 1 (O : Set (ℝ^n))) :
    restrictCLM W.isOpen.measurableSet hWO
      (WeightedCalderon.WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u) =
    restrictCLM W.isOpen.measurableSet hWO u := by
  apply wkpBaseCoordinateCLM_injective W.isOpen
  simp only [wkpBaseCoordinateCLM_apply]
  apply Lp.ext
  have hl := restrictCLM_apply_ae W.isOpen.measurableSet hWO
    (WeightedCalderon.WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u)
    (baseIndex n 1)
  have hr := restrictCLM_apply_ae W.isOpen.measurableSet hWO u (baseIndex n 1)
  have hm := WeightedCalderon.WeakProblem.compactScalarSobolevMultiplier_base_ae
    O (2 : ENNReal) χ hχ hχc u
  have hmW := ae_restrict_of_ae_restrict_of_subset hWO hm
  have hx : ∀ᵐ x ∂domainMeasure n (W : Set (ℝ^n)), x ∈ (W : Set (ℝ^n)) :=
    ae_restrict_mem W.isOpen.measurableSet
  filter_upwards [hl,hr,hmW,hx] with x hlx hrx hmx hxW
  rw [hlx,hrx]
  simpa only [wkpCoordinateCLM_apply,hχone hxW,one_mul] using hmx

theorem scalarMultiplier_coordinate_eq_on
    (O W : Opens (ℝ^n)) (hWO : (W : Set (ℝ^n)) ⊆ O)
    (χ : ℝ^n → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχone : EqOn χ (fun _ => 1) (W : Set (ℝ^n)))
    (u : HkSpaceOn n 1 (O : Set (ℝ^n))) (a : DerivIndex n 1) :
    ((((WeightedCalderon.WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u) :
      WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n (W : Set (ℝ^n))]
        (((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a) : ℝ^n → ℝ) := by
  have heq := restrict_scalarMultiplier_eq O W hWO χ hχ hχc hχone u
  have hl := restrictCLM_apply_ae W.isOpen.measurableSet hWO
    (WeightedCalderon.WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u) a
  have hr := restrictCLM_apply_ae W.isOpen.measurableSet hWO u a
  rw [heq] at hl
  exact hl.symm.trans hr

end WeightedCalderon.PhysicalExterior
