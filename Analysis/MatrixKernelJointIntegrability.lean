module
public import MatrixKernelLocalIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual JOINT local L1, including the diagonal, for the source-defined
matrix kernel. The genuine common smooth column majorant on each compact
source set controls the outer integral on every compact pole set. Fubini's
integrability criterion then applies to the actual measurable kernel.
No joint integrability or two-variable distribution certificate is supplied.
Codex AI; Mathlib product integration and actual
Fatou/compact-column source bounds are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),
  MatrixEllipticLowerBound (C x) α)
local notation "Kern" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "props" => actualMatrixSourceKernel_properties D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
include hPoint

theorem matrixKernel_integrable_product_compacts
    (L K : Set (Space (m+1))) (hL : IsCompact L) (hK : IsCompact K)
    (hLD : L⊆D.carrier) (hKD : K⊆D.carrier) :
    Integrable Kern ((SobolevSpace.domainMeasure (m+1) L).prod
      (SobolevSpace.domainMeasure (m+1) K)) := by
  obtain ⟨g,hg,hbound⟩ := matrixKernel_compact_column_bound D C hC hA hPoint K hK hKD
  have hsm : AEStronglyMeasurable Kern
      ((SobolevSpace.domainMeasure (m+1) L).prod
        (SobolevSpace.domainMeasure (m+1) K)) := props.2.1.aestronglyMeasurable
  apply (integrable_prod_iff hsm).2
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem hL.measurableSet] with q hq
    exact (hbound q (hLD hq)).1
  · have hgI : Integrable g (SobolevSpace.domainMeasure (m+1) L) := by
      change IntegrableOn g L volume
      exact ContinuousOn.integrableOn_compact hL hg.continuous.continuousOn
    apply hgI.mono' hsm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem hL.measurableSet] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg
      (integral_nonneg fun y => norm_nonneg (Kern (q,y)))]
    calc
      _ = ∫ y,Kern (q,y) ∂SobolevSpace.domainMeasure (m+1) K := by
        apply integral_congr_ae
        exact .of_forall fun y => Real.norm_of_nonneg (props.2.2.2.2.1 (q,y))
      _ ≤ g q := (hbound q (hLD hq)).2

theorem matrixKernel_integrableOn_compact_product
    (L K : Set (Space (m+1))) (hL : IsCompact L) (hK : IsCompact K)
    (hLD : L⊆D.carrier) (hKD : K⊆D.carrier) :
    IntegrableOn Kern (L×ˢK) volume := by
  have h := matrixKernel_integrable_product_compacts D C hC hA hPoint L K hL hK hLD hKD
  change Integrable Kern (volume.restrict (L×ˢK))
  rw [Measure.volume_eq_prod]
  simpa only [SobolevSpace.domainMeasure,Measure.prod_restrict] using h

theorem matrixKernel_joint_locallyIntegrable
    : LocallyIntegrableOn Kern
      ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1)))) volume := by
  apply (locallyIntegrableOn_iff
    (D.carrier.isOpen.prod D.carrier.isOpen).isLocallyClosed).2
  intro S hSD hS
  let L := Prod.fst '' S
  let K := Prod.snd '' S
  have hL : IsCompact L := hS.image continuous_fst
  have hK : IsCompact K := hS.image continuous_snd
  have hLD : L⊆D.carrier := by
    rintro x ⟨z,hz,rfl⟩
    exact (hSD hz).1
  have hKD : K⊆D.carrier := by
    rintro x ⟨z,hz,rfl⟩
    exact (hSD hz).2
  apply (matrixKernel_integrableOn_compact_product D C hC hA hPoint
    L K hL hK hLD hKD).mono_set
  intro z hz
  exact ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩

theorem matrixKernel_joint_locallyIntegrable_restrict
    : LocallyIntegrableOn Kern
      ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1))))
      (volume.restrict
        ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1))))) :=
  (matrixKernel_joint_locallyIntegrable D C hC hA hPoint).mono_measure
    Measure.restrict_le_self

end WeightedCalderon.PhysicalExterior
