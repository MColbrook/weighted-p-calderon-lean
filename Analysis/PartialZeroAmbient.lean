module
public import SupportedExteriorSobolev
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero

/-! Actual coordinatewise zero extension from O to an ambient open room A.
This is initially an L2 graph bundle only; no weak derivative preservation
is asserted here. Exact coordinates, restriction and norm preservation are
proved using pinned Lp zero extension. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def partialZeroAmbient (A O : Opens (ℝ^n)) :
    HkSpaceOn n 1 (O : Set (ℝ^n)) →L[ℝ] WkpAmbientOn n 1 2 (A : Set (ℝ^n)) :=
  (restrictAmbient (Set.subset_univ (A : Set (ℝ^n)))).comp
    ((zeroExtendAmbient O.isOpen.measurableSet).comp
      (wkpSubmoduleOn n 1 2 (O : Set (ℝ^n))).subtypeL)

theorem partialZeroAmbient_coordinate_ae (A O : Opens (ℝ^n))
    (u : HkSpaceOn n 1 (O : Set (ℝ^n))) (a : DerivIndex n 1) :
    ((partialZeroAmbient A O u) a : ℝ^n → ℝ) =ᵐ[domainMeasure n (A : Set (ℝ^n))]
      (O : Set (ℝ^n)).indicator
        (((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a) : ℝ^n → ℝ) := by
  have hr := restrictDerivLp_apply_ae (subset_univ (A : Set (ℝ^n)))
    (Extension.Lp.zeroExtendLp O.isOpen.measurableSet
      ((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a))
  have hz := Extension.Lp.zeroExtendLp_apply_ae O.isOpen.measurableSet
    ((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a)
  have hzA : (Extension.Lp.zeroExtendLp O.isOpen.measurableSet
      ((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n (A : Set (ℝ^n))]
        Extension.Lp.extensionByZero ((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a) := by
    simp only [domainMeasure,Measure.restrict_univ] at hz
    exact ae_restrict_of_ae (s := (A : Set (ℝ^n))) hz
  change (restrictDerivLp (subset_univ (A : Set (ℝ^n)))
    (Extension.Lp.zeroExtendLp O.isOpen.measurableSet
      ((u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) a)) : ℝ^n → ℝ) =ᵐ[_] _
  exact hr.trans hzA

theorem norm_partialZeroAmbient_le (A O : Opens (ℝ^n))
    (u : HkSpaceOn n 1 (O : Set (ℝ^n))) :
    ‖partialZeroAmbient A O u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖zeroExtendAmbient O.isOpen.measurableSet
        (u : WkpAmbientOn n 1 2 (O : Set (ℝ^n)))‖ :=
      norm_restrictAmbient_apply_le _ _
    _ = ‖u‖ := norm_zeroExtendAmbient _ _

theorem restrict_partialZeroAmbient (A O : Opens (ℝ^n))
    (hOA : (O : Set (ℝ^n)) ⊆ A) (u : HkSpaceOn n 1 (O : Set (ℝ^n))) :
    restrictAmbient hOA (partialZeroAmbient A O u) =
      (u : WkpAmbientOn n 1 2 (O : Set (ℝ^n))) := by
  apply PiLp.ext
  intro a
  simp only [restrictAmbient_apply]
  apply Lp.ext
  have hr := restrictDerivLp_apply_ae hOA ((partialZeroAmbient A O u) a)
  have hz := partialZeroAmbient_coordinate_ae A O u a
  have hzO := ae_restrict_of_ae_restrict_of_subset hOA hz
  have hm : ∀ᵐ x ∂domainMeasure n (O : Set (ℝ^n)), x ∈ (O : Set (ℝ^n)) :=
    ae_restrict_mem O.isOpen.measurableSet
  filter_upwards [hr,hzO,hm] with x hrx hzx hxO
  rw [hrx,hzx,indicator_of_mem hxO]

theorem norm_partialZeroAmbient (A O : Opens (ℝ^n))
    (hOA : (O : Set (ℝ^n)) ⊆ A) (u : HkSpaceOn n 1 (O : Set (ℝ^n))) :
    ‖partialZeroAmbient A O u‖ = ‖u‖ := by
  apply le_antisymm (norm_partialZeroAmbient_le A O u)
  have h := norm_restrictAmbient_apply_le hOA (partialZeroAmbient A O u)
  rw [restrict_partialZeroAmbient A O hOA u] at h
  exact h

end WeightedCalderon.PhysicalExterior
