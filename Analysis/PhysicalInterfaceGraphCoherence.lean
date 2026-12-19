module
public import PhysicalInterfaceGraphRecovery
/-! Two genuine open sides determine the entire H1 graph on a physical room.
The original frontier is genuinely volume-null by its smooth atlas. No connectedness
of the exterior or equality of a cutoff extension away from the room is used.
Codex AI; actual smooth-boundary nullity, true Sobolev
base-coordinate uniqueness and the attributed physical two-side proof are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physicalInterfaceGraphCoherence
    (D Dhat : SmoothBoundedDomain (m+1)) (O W : Opens (Space (m+1)))
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hW : (W : Set (Space (m+1)))⊆Dhat.carrier)
    (U V : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hD : restrictCLM (D.carrier.isOpen.inter W.isOpen).measurableSet
        (subset_univ ((D.carrier : Set (Space (m+1)))∩(W : Set (Space (m+1))))) U =
      restrictCLM (D.carrier.isOpen.inter W.isOpen).measurableSet
        (subset_univ ((D.carrier : Set (Space (m+1)))∩(W : Set (Space (m+1))))) V)
    (hO : restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1)))) U =
      restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1)))) V) :
    restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) U =
      restrictCLM W.isOpen.measurableSet (subset_univ (W : Set (Space (m+1)))) V := by
  have hdU := restrictCLM_apply_ae (D.carrier.isOpen.inter W.isOpen).measurableSet
    (subset_univ ((D.carrier : Set (Space (m+1)))∩(W : Set (Space (m+1)))))
      U (baseIndex (m+1) 1)
  have hdV := restrictCLM_apply_ae (D.carrier.isOpen.inter W.isOpen).measurableSet
    (subset_univ ((D.carrier : Set (Space (m+1)))∩(W : Set (Space (m+1)))))
      V (baseIndex (m+1) 1)
  rw [hD] at hdU
  have hd : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      ((D.carrier : Set (Space (m+1)))∩(W : Set (Space (m+1)))),
      wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM V x := by
    filter_upwards [hdU,hdV] with x hu hv
    exact hu.symm.trans hv
  have hoU := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) U (baseIndex (m+1) 1)
  have hoV := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) V (baseIndex (m+1) 1)
  rw [hO] at hoU
  have ho : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))),
      wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM V x := by
    filter_upwards [hoU,hoV] with x hu hv
    exact hu.symm.trans hv
  have hdg := (ae_restrict_iff' (D.carrier.isOpen.inter W.isOpen).measurableSet).mp hd
  have hog := (ae_restrict_iff' O.isOpen.measurableSet).mp ho
  have hnf : ∀ᵐ x ∂(volume : Measure (Space (m+1))),
      x∉frontier (D.carrier : Set (Space (m+1))) :=
    compl_mem_ae_iff.mpr (volume_frontier_smoothBoundedDomain D)
  apply wkpBaseCoordinateCLM_injective W.isOpen
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hdg,ae_restrict_of_ae hog,
    ae_restrict_of_ae hnf,
    ae_restrict_mem (μ := (volume : Measure (Space (m+1)))) W.isOpen.measurableSet,
    restrictCLM_apply_ae W.isOpen.measurableSet
      (subset_univ (W : Set (Space (m+1)))) U (baseIndex (m+1) 1),
    restrictCLM_apply_ae W.isOpen.measurableSet
      (subset_univ (W : Set (Space (m+1)))) V (baseIndex (m+1) 1)]
      with x hd ho hn hx hu hv
  apply hu.trans
  apply Eq.trans _ hv.symm
  by_cases hxD : x∈D.carrier
  · simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using hd ⟨hxD,hx⟩
  · have hnc : x∉closure (D.carrier : Set (Space (m+1))) := by
      intro hc
      apply hn
      rw [D.carrier.isOpen.frontier_eq]
      exact ⟨hc,hxD⟩
    have hxO : x∈(O : Set (Space (m+1))) := by
      rw [hExterior]
      exact ⟨hW hx,hnc⟩
    exact ho hxO

end WeightedCalderon.PhysicalExterior
