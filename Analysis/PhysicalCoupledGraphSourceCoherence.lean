module
public import PhysicalObservedFullSource
public import PhysicalSupportedObservedSourceCoherence
public import SupportedL2Source
/-! Genuine compact-room graph agreement identifies the WHOLE coupled state.
The forcing is the actual supported L2 source extension. Whole H1 graph equality
on the room gives actual local L2 observation equality, and full-energy uniqueness
then fixes both coordinates. No equality of arbitrary cutoff extensions outside
that room is needed. Codex AI; actual restriction graph,
supported source extension and proved Hilbert load locality reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem coupledWindowBaseReadout_eq_on_graph_room
    (Ω W : Opens (Space (m+1))) (hWΩ : (W : Set (Space (m+1)))⊆Ω)
    (G1 G2 : P→L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hGraph : ∀ t : P,
      restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G1 t)=
        restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G2 t))
    (t : P) :
    (coupledWindowBaseReadout Ω G1 t : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
        (coupledWindowBaseReadout Ω G2 t : Space (m+1)→ℝ) := by
  have hd1 := restrictCLM_apply_ae Ω.isOpen.measurableSet
    (subset_univ (Ω : Set (Space (m+1)))) (G1 t) (baseIndex (m+1) 1)
  have hd2 := restrictCLM_apply_ae Ω.isOpen.measurableSet
    (subset_univ (Ω : Set (Space (m+1)))) (G2 t) (baseIndex (m+1) 1)
  have hw1 := restrictCLM_apply_ae W.isOpen.measurableSet
    (subset_univ (W : Set (Space (m+1)))) (G1 t) (baseIndex (m+1) 1)
  have hw2 := restrictCLM_apply_ae W.isOpen.measurableSet
    (subset_univ (W : Set (Space (m+1)))) (G2 t) (baseIndex (m+1) 1)
  rw [hGraph t] at hw1
  filter_upwards [ae_mono (domainMeasure_le hWΩ) hd1,
    ae_mono (domainMeasure_le hWΩ) hd2,hw1,hw2] with x hd1 hd2 hw1 hw2
  exact hd1.trans (hw1.symm.trans (hw2.trans hd2.symm))

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem fullPairObservedSource_eq_of_supported_graph_room
    (Ω W : Opens (Space (m+1))) (hWΩ : (W : Set (Space (m+1)))⊆Ω)
    (B : X→L[ℝ] X→L[ℝ] ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ] Y) (hB : IsCoercive B)
    (G1 G2 : (X×M)→L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hGraph : ∀ t : X×M,
      restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G1 t)=
        restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) (G2 t))
    (F : DerivLp (m+1) 2 (W : Set (Space (m+1)))) :
    fullPairObservedSource B M L (coupledWindowBaseReadout Ω G1) hB
        (sourceExtension (Ω : Set (Space (m+1))) (W : Set (Space (m+1))) W.isOpen.measurableSet F)=
      fullPairObservedSource B M L (coupledWindowBaseReadout Ω G2) hB
        (sourceExtension (Ω : Set (Space (m+1))) (W : Set (Space (m+1))) W.isOpen.measurableSet F) := by
  apply fullPairObservedSource_eq_of_supported_local_readouts B M L _ _ hB
    _ (W : Set (Space (m+1))) W.isOpen.measurableSet
  · intro t
    have h := coupledWindowBaseReadout_eq_on_graph_room Ω W hWΩ G1 G2 hGraph t
    simpa only [SobolevSpace.domainMeasure,
      Measure.restrict_restrict W.isOpen.measurableSet,inter_eq_left.mpr hWΩ] using h
  · exact sourceExtension_zero_outside
      (Ω : Set (Space (m+1))) (W : Set (Space (m+1))) W.isOpen.measurableSet F

end WeightedCalderon.PhysicalExterior
