module
public import GreenGermJointDistribution
public import NativeProductDomainRestriction

/-! Actual LF restriction of the constructed Green function distribution.
The true compact test keeps its whole ambient function under inclusion;
support makes the larger and smaller integrals equal. This identifies
the OFF-DIAGONAL reading of the SAME globally constructed distribution.
Codex AI; attributed Mathlib support and
set-integral calculus and existing genuine LF inclusions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem productFunctionDistribution_restrict
    (O U : Opens (E × E)) (hOU : O ≤ U) (f : E × E → ℝ)
    (hU : LocallyIntegrableOn f (U : Set (E × E))
      (volume.restrict (U : Set (E × E)))) :
    (Distribution.ofFun U f (volume.restrict (U : Set (E × E))) ⊤).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(U,ℝ)) =
        Distribution.ofFun O f (volume.restrict (O : Set (E × E))) ⊤ := by
  have hO : LocallyIntegrableOn f (O : Set (E × E))
      (volume.restrict (O : Set (E × E))) :=
    (hU.mono_set hOU).mono_measure (Measure.restrict_mono_set volume hOU)
  ext Ψ
  change Distribution.ofFun U f (volume.restrict (U : Set (E × E))) ⊤
    (TestFunction.monoCLM ℝ Ψ) = _
  rw [Distribution.ofFun_apply hU,Distribution.ofFun_apply hO]
  change (∫ z, (TestFunction.monoCLM ℝ Ψ : 𝓓(U,ℝ)) z * f z
    ∂volume.restrict (U : Set (E × E))) =
      ∫ z, Ψ z * f z ∂volume.restrict (O : Set (E × E))
  simp_rw [native_test_inclusion_apply hOU]
  have hz : ∀ z, z ∉ (O : Set (E × E)) → Ψ z * f z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport
      (fun ht => hz (Ψ.tsupport_subset ht)),zero_mul]
  have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (U : Set (E × E))) hz
  simpa only [Measure.restrict_restrict O.isOpen.measurableSet,
    Set.inter_eq_left.mpr hOU] using hi.symm

theorem actualMetricGreenKernelDistribution_offDiagonal
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (H : E × E → ℝ)
    (hJoint : LocallyIntegrableOn H ((S : Set E) ×ˢ (S : Set E)) volume) :
    (actualMetricGreenKernelDistribution S g H).comp
      (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1 * H z * chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤ := by
  apply productFunctionDistribution_restrict
  · intro z hz
    exact ⟨hz.1,hz.2.1⟩
  · exact (actualMetricGreenKernel_weighted_joint_locallyIntegrable
      S g hg H hJoint).mono_measure Measure.restrict_le_self

end WeightedCalderon.DistributionRegularity
