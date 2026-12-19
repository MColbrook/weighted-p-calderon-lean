module
public import ActualSuperquadraticH10Embedding
public import CompactScalarSobolevMultiplier

/-! Exact cutoff recovery of the SAME completed H01 variation. This applies
to every bounded H01 readout having the previously constructed base formula,
so no definitional identification of an existential readout is assumed.
Actual dense-test recovery identifies the local graph with zero extension;
the real cutoff then gives the entire physical graph, not merely its cost.
Codex AI, reusing pinned graph uniqueness, actual
H01 zero-extension/density and attributed completion readout proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
variable (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
variable (hγ : SmoothPositiveWeight D.carrier γ)
variable (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
variable (V : Set (Space (m+1))) (hV : IsOpen V)
variable (I : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
  HkSpaceOn (m+1) 1 V)
variable (hi : let b := actualContinuousSourceBounds D p γ a hγ ha
  ∀ ψ : SmoothTest D.carrier,
    I (testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
      b.weight_nonneg b.weight_upper b.field_memLp ψ)=testRestriction D V hV ψ)
variable (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
variable (hχc : HasCompactSupport χ) (hχV : tsupport χ⊆V)
variable (T : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
variable (hT : ∀ z,
  (wkpBaseCoordinateCLM (T z : HkSpaceOn (m+1) 1
    (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
    =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      fun x => χ x*wkpBaseCoordinateCLM (I z) x)

include hi hχV hT in
theorem actualSuperquadraticCutoffRecovery
    (U : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    (T (actualSuperquadraticH10Embedding D hp γ a hγ ha U) :
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) =
    compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc U.val := by
  have hI := actualSuperquadraticReadout_on_H10 D hp γ a hγ ha V hV I hi U
  have hR := restrictCLM_apply_ae hV.measurableSet (subset_univ V)
    (zeroExtendWkp0 D.carrier.isOpen.measurableSet U) (baseIndex (m+1) 1)
  rw [← hI] at hR
  change ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict V,
    wkpBaseCoordinateCLM (I (actualSuperquadraticH10Embedding D hp γ a hγ ha U)) x =
      wkpBaseCoordinateCLM (zeroExtendWkp0 D.carrier.isOpen.measurableSet U) x at hR
  have hRglobal := (ae_restrict_iff' hV.measurableSet).mp hR
  have hRD := hRglobal.filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_le_self :
      SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) ≤ volume))
  have hZ := zeroExtendWkp0_coordinate_ae_on D.carrier.isOpen.measurableSet U
    (baseIndex (m+1) 1)
  apply wkpBaseCoordinateCLM_injective D.carrier.isOpen
  apply Lp.ext
  filter_upwards [hT (actualSuperquadraticH10Embedding D hp γ a hγ ha U),hRD,hZ,
    compactScalarSobolevMultiplier_base_ae D.carrier (2 : ENNReal) χ hχ hχc U.val]
      with x hTx hRx hZx hMx
  change wkpBaseCoordinateCLM
    (T (actualSuperquadraticH10Embedding D hp γ a hγ ha U) :
      HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) x =
    wkpBaseCoordinateCLM
      (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc U.val) x
  rw [hTx]
  change χ x*wkpBaseCoordinateCLM
      (I (actualSuperquadraticH10Embedding D hp γ a hγ ha U)) x =
    wkpCoordinateCLM (baseIndex (m+1) 1)
      (compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc U.val) x
  rw [hMx]
  by_cases hxV : x∈V
  · rw [hRx hxV]
    exact congrArg (fun r : ℝ => χ x*r) hZx
  · have hzero : χ x=0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxV (hχV hs))
    rw [hzero,zero_mul,zero_mul]

end WeightedCalderon.PhysicalExterior
