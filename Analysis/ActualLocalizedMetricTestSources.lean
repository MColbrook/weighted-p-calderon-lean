module
public import MetricVolumeCompactTestSources
public import CompactExteriorSourceReadout
/-! Exact compact metric test loads for the SAME actual normalizer, and genuine
localization into any open source room containing the actual compact support.
The zero extensions are identified in the native enlarged-domain L2 space.
Codex AI; actual metric measure comparison, native
test multipliers, Lp extensionality and compact test extension proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_normalized_metric_compact_test_source
    (O : Opens (X (m+1))) (hOb : Bornology.IsBounded (O : Set (X (m+1))))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (φ : SmoothTest O) (F : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g))
    (hF : (F : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure (O : Set (X (m+1))) g] φ)
    (N : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g) →L[ℝ]
      DerivLp (m+1) 2 (O : Set (X (m+1))))
    (hN : ∀ f,(N f : X (m+1)→ℝ)=ᵐ[volume.restrict (O : Set (X (m+1)))]
      (fun x => chartVolume g x*f x)) :
    N F=compactTestSource O hOb
      (localNativeTestMultiplier (Nat.succ_pos m) O (chartVolume g)
        ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ) := by
  have hFDx := (actual_metric_volume_ae_iff O hOb g hg _).mp hF
  apply Lp.ext
  filter_upwards [hN F,hFDx,
    compactTestSource_ae O hOb
      (localNativeTestMultiplier (Nat.succ_pos m) O (chartVolume g)
        ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ)] with x hNx hFx hφx
  rw [hNx,hFx,hφx,localNativeTestMultiplier_apply]
  exact mul_comm _ _

theorem actual_compact_test_source_extension_eq
    (D : SmoothBoundedDomain (m+1)) (O U : Opens (X (m+1)))
    (hOD : O≤D.carrier) (hUD : U≤D.carrier)
    (φ : SmoothTest O) (ψ : SmoothTest U) (hValues : ∀ x,φ x=ψ x) :
    sourceExtension (D.carrier : Set (X (m+1))) (O : Set (X (m+1)))
        O.isOpen.measurableSet (compactTestSource O (D.bounded.subset hOD) φ)=
      sourceExtension (D.carrier : Set (X (m+1))) (U : Set (X (m+1)))
        U.isOpen.measurableSet (compactTestSource U (D.bounded.subset hUD) ψ) := by
  rw [sourceExtension_actual_compact_test D.carrier O D.bounded hOD,
    sourceExtension_actual_compact_test D.carrier U D.bounded hUD]
  apply Lp.ext
  filter_upwards [
    compactTestSource_ae D.carrier D.bounded
      ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
    compactTestSource_ae D.carrier D.bounded
      ((TestFunction.monoCLM ℝ : 𝓓(U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) ψ)] with x hx hy
  rw [hx,hy,native_test_inclusion_apply hOD,native_test_inclusion_apply hUD]
  exact hValues x

theorem exists_actual_localized_normalized_metric_test_source
    (D : SmoothBoundedDomain (m+1)) (O U : Opens (X (m+1)))
    (hOD : O≤D.carrier) (hUD : U≤D.carrier)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (φ : SmoothTest O) (hSupport : tsupport φ.toFun⊆(U : Set (X (m+1))))
    (F : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g))
    (hF : (F : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure (O : Set (X (m+1))) g] φ)
    (N : Lp ℝ 2 (metricVolumeMeasure (O : Set (X (m+1))) g) →L[ℝ]
      DerivLp (m+1) 2 (O : Set (X (m+1))))
    (hN : ∀ f,(N f : X (m+1)→ℝ)=ᵐ[volume.restrict (O : Set (X (m+1)))]
      (fun x => chartVolume g x*f x)) :
    ∃ ψ : SmoothTest U,(∀ x,ψ x=φ x) ∧
      sourceExtension (D.carrier : Set (X (m+1))) (O : Set (X (m+1)))
          O.isOpen.measurableSet (N F)=
        sourceExtension (D.carrier : Set (X (m+1))) (U : Set (X (m+1)))
          U.isOpen.measurableSet
          (compactTestSource U (D.bounded.subset hUD)
            (localNativeTestMultiplier (Nat.succ_pos m) U (chartVolume g)
              ((contDiffOn_metric_volume hg).mono (subset_univ _)) ψ)) := by
  let ψ : SmoothTest U :=
    { toFun := φ.toFun
      contDiff' := φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport
      tsupport_subset' := hSupport }
  refine ⟨ψ,fun _ => rfl,?_⟩
  rw [actual_normalized_metric_compact_test_source O (D.bounded.subset hOD) g hg φ F hF N hN]
  apply actual_compact_test_source_extension_eq D O U hOD hUD
  intro x
  rw [localNativeTestMultiplier_apply,localNativeTestMultiplier_apply]
  rfl

end WeightedCalderon.PhysicalExterior
