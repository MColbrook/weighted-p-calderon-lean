module
public import ActualMatchedCollarMetricGreen
public import NativeMetricGreenOffDiagonalPotential
/-! Genuine native off-diagonal reading from the ACTUAL two-density
function action on the larger physical domain. Test support, actual
product restricted volume, and set integration construct the native
reading; no off-diagonal certificate is supplied in this interface.
The true metric source potential then has the literal weighted kernel
integral away from its compact source. Codex AI
Codex AI; attributed native potential/off-diagonal
calculus and Mathlib set/product integration reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity CalderonN
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem metric_kernel_offDiagonal_reading_of_actual_function_action
    (D : SmoothBoundedDomain (m+1)) (N : Opens E) (hND : N≤D.carrier)
    (g : MetricField (m+1)) (hgN : SmoothMetric (N : Set E) g)
    (T : 𝓓'(nativeProductDomain N N,ℝ)) (H : E×E→ℝ)
    (hH : ContDiffOn ℝ ∞ H (OffDiagonal (N : Set E)))
    (hRep : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=∫ z,Ψ z*((chartVolume g z.1*chartVolume g z.2)*H z)
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))) :
    T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain N)
        (fun z => chartVolume g z.1*H z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) ⊤ := by
  have hOD : (nativeOffDiagonalDomain N : Set (E×E))⊆
      (D.carrier : Set E)×ˢ(D.carrier : Set E) :=
    fun z hz => ⟨hND hz.1,hND hz.2.1⟩
  have hON : nativeOffDiagonalDomain N≤nativeProductDomain N N :=
    fun z hz => ⟨hz.1,hz.2.1⟩
  have hli : LocallyIntegrableOn (fun z => chartVolume g z.1*H z*chartVolume g z.2)
      (nativeOffDiagonalDomain N : Set (E×E))
      (volume.restrict (nativeOffDiagonalDomain N : Set (E×E))) :=
    (metric_kernel_density_contDiffOn N g hgN H hH).continuousOn.locallyIntegrableOn
      (nativeOffDiagonalDomain N).isOpen.measurableSet
  ext Ψ
  change T ((TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ)=_
  rw [hRep,Distribution.ofFun_apply hli]
  change (∫ z,((TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain N,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ)) Ψ) z*
      ((chartVolume g z.1*chartVolume g z.2)*H z)
      ∂(volume.restrict (D.carrier : Set E)).prod (volume.restrict (D.carrier : Set E)))=_
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  calc
    _ = ∫ z,Ψ z*(chartVolume g z.1*H z*chartVolume g z.2)
        ∂volume.restrict ((D.carrier : Set E)×ˢ(D.carrier : Set E)) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [native_test_inclusion_apply hON Ψ]
      ring
    _ = ∫ z,Ψ z*(chartVolume g z.1*H z*chartVolume g z.2)
        ∂volume.restrict (nativeOffDiagonalDomain N : Set (E×E)) := by
      have hz : ∀ z,z∉(nativeOffDiagonalDomain N : Set (E×E)) →
          Ψ z*(chartVolume g z.1*H z*chartVolume g z.2)=0 := by
        intro z h
        rw [image_eq_zero_of_notMem_tsupport (fun ht => h (Ψ.tsupport_subset ht)),zero_mul]
      have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := volume.restrict ((D.carrier : Set E)×ˢ(D.carrier : Set E))) hz
      simpa only [Measure.restrict_restrict (nativeOffDiagonalDomain N).isOpen.measurableSet,
        inter_eq_left.mpr hOD] using hi.symm
    _ = _ := by simp only [smul_eq_mul]

theorem native_metric_source_integral_of_actual_function_action
    (D : SmoothBoundedDomain (m+1)) (N : Opens E) (hND : N≤D.carrier)
    (g : MetricField (m+1)) (hgN : SmoothMetric (N : Set E) g)
    (T : 𝓓'(nativeProductDomain N N,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) N N g hgN Ψ)=
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (N : Set E))
    (H : E×E→ℝ) (hH : ContDiffOn ℝ ∞ H (OffDiagonal (N : Set E)))
    (hRep : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=∫ z,Ψ z*((chartVolume g z.1*chartVolume g z.2)*H z)
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)))
    (f : SmoothTest N) :
    EqOn (nativeMetricGreenSourcePotential (Nat.succ_pos m) N g hgN T hT f)
      (fun x => ∫ y,H (x,y)*f y*chartVolume g y)
      ((N : Set E)\tsupport (f : E→ℝ)) := by
  exact native_metric_kernel_source_integral_off_support N g hgN T H hH
    (metric_kernel_offDiagonal_reading_of_actual_function_action D N hND g hgN T H hH hRep)
    f _ (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) N g hgN T hT f)
    (nativeMetricGreenSourcePotential_reading (Nat.succ_pos m) N g hgN T hT f)

end WeightedCalderon.PhysicalExterior
