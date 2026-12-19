module
public import PhysicalBoundaryVolumeNull
public import PhysicalSmoothTestGradient
public import CompactScalarSobolevMultiplier

/-! Exact recovery on the WHOLE enlarged domain. Nullness of the actual
smooth interface transfers arbitrary a.e. identities from both true open
sides. Graph uniqueness then recovers a whole H1 graph. A physical smooth
test supported where the real cutoff is one is unchanged on all of D,
including outside that support.
Codex AI; genuine atlas-nullness, graph restriction
and compact scalar multiplication proofs are attributed and reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physicalInterface_ae_transfer {β : Type*}
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    {f g : Space (m+1) → β}
    (hd : f=ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g)
    (ho : f=ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))] g) :
    f=ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))] g := by
  have hdg := (ae_restrict_iff' D.carrier.isOpen.measurableSet).mp hd
  have hog := (ae_restrict_iff' O.isOpen.measurableSet).mp ho
  have hnf : ∀ᵐ x ∂(volume : Measure (Space (m+1))),
      x∉frontier (D.carrier : Set (Space (m+1))) :=
    compl_mem_ae_iff.mpr (volume_frontier_smoothBoundedDomain D)
  filter_upwards [ae_restrict_of_ae hdg,ae_restrict_of_ae hog,
    ae_restrict_of_ae hnf,
    ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
      Dhat.carrier.isOpen.measurableSet] with x hd ho hn hx
  by_cases hxD : x∈D.carrier
  · exact hd hxD
  · have hnc : x∉closure (D.carrier : Set (Space (m+1))) := by
      intro hc
      apply hn
      rw [D.carrier.isOpen.frontier_eq]
      exact ⟨hc,hxD⟩
    apply ho
    rw [hExterior]
    exact ⟨hx,hnc⟩

theorem physicalInterfaceExactGraphRecovery
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (U V : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hD : restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (m+1)))) U =
      restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (m+1)))) V)
    (hO : restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1)))) U =
      restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1)))) V) :
    restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) U =
      restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) V := by
  have hdU := restrictCLM_apply_ae D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) U (baseIndex (m+1) 1)
  have hdV := restrictCLM_apply_ae D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) V (baseIndex (m+1) 1)
  rw [hD] at hdU
  have hoU := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) U (baseIndex (m+1) 1)
  have hoV := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (Space (m+1)))) V (baseIndex (m+1) 1)
  rw [hO] at hoU
  have hbase := physicalInterface_ae_transfer D Dhat O hExterior
    (hdU.symm.trans hdV) (hoU.symm.trans hoV)
  apply wkpBaseCoordinateCLM_injective Dhat.carrier.isOpen
  apply Lp.ext
  filter_upwards [hbase,
    restrictCLM_apply_ae Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) U (baseIndex (m+1) 1),
    restrictCLM_apply_ae Dhat.carrier.isOpen.measurableSet
      (subset_univ (Dhat.carrier : Set (Space (m+1)))) V (baseIndex (m+1) 1)]
      with x hx hu hv
  exact hu.trans (hx.trans hv.symm)

theorem physicalSupportedTestCutoff_eq
    (D : SmoothBoundedDomain (m+1))
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (W : Set (Space (m+1))) (hone : EqOn χ (fun _ => 1) W)
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆W) :
    compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (Space (m+1))))
          (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) =
      restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (m+1))))
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ) := by
  let U := restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1))))
    (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
  apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
  apply Lp.ext
  filter_upwards [compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal)
      χ hχ hχc U,physicalTestRestriction_base_ae D.carrier φ] with x hm hu
  change wkpCoordinateCLM (baseIndex (m+1) 1)
      (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc U) x =
    wkpCoordinateCLM (baseIndex (m+1) 1) U x
  rw [hm]
  change χ x*wkpBaseCoordinateCLM U x=wkpBaseCoordinateCLM U x
  rw [hu]
  by_cases hz : φ.1.toFun x=0
  · rw [hz,mul_zero]
  · rw [hone (hφ (subset_tsupport φ.1.toFun hz)),one_mul]

end WeightedCalderon.PhysicalExterior
