module
public import ActualLocalRestrictedSourceReadings
public import CompactTestRoomIntegral
public import MetricTestRowTransport
public import ActualSourceKernelRectangle
/-! Pointwise covariance of genuine kernel rectangles for TWO fixed physical
sources under the actual boundary coordinate map. Every compact test and
weighted native source is constructed; whole H1 covariance identifies the
actual smooth potentials, and actual metric measure change identifies rows.
The operators, metrics and rectangles are the SAME selected ones throughout.
Codex AI; attributed native kernel cross readouts,
actual H1/metric change of variables and distribution injectivity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_paired_source_kernel_rectangles_agree_on_room
    (D₁ D₂ : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hSourceD : E.source⊆D₁.carrier) (hTargetD : E.target⊆D₂.carrier)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (metricVolumeMeasure E.source g₁))
    (hT : ∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => f (E x)))
    (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
    (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target)
    (hN₁ : ∀ f,(N₁ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.source]
      (fun x => chartVolume g₁ x*f x))
    (hN₂ : ∀ f,(N₂ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.target]
      (fun x => chartVolume g₂ x*f x))
    (Q₁ : DerivLp (m+1) 2 (D₁.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₁.carrier : Set (X (m+1))))
    (Q₂ : DerivLp (m+1) 2 (D₂.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₂.carrier : Set (X (m+1))))
    (hState : ∀ F : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
      restrictCLM E.open_source.measurableSet hSourceD
        (Q₁ (sourceExtension (D₁.carrier : Set (X (m+1))) E.source
          E.open_source.measurableSet (N₁ (T F)))).val=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
        (restrictCLM E.open_target.measurableSet hTargetD
          (Q₂ (sourceExtension (D₂.carrier : Set (X (m+1))) E.target
            E.open_target.measurableSet (N₂ F))).val))
    (R₁ R₂ : Set (X (m+1)))
    (r₁ : ActualSourceKernelRectangle D₁ Q₁ R₁)
    (r₂ : ActualSourceKernelRectangle D₂ Q₂ R₂)
    (W : Opens (X (m+1)))
    (hWT : (W : Set (X (m+1)))⊆E.target)
    (hWU₂ : (W : Set (X (m+1)))⊆(r₂.U : Set (X (m+1))))
    (hWiU₁ : ∀ y∈(W : Set (X (m+1))),E.symm y∈(r₁.U : Set (X (m+1)))) :
    ∀ x∈(r₁.V : Set (X (m+1)))∩E.source,E x∈(r₂.V : Set (X (m+1))) →
      ∀ y∈(W : Set (X (m+1))),r₁.kernel (x,E.symm y)=r₂.kernel (E x,y) := by
  intro x hx hx₂
  have hSource : Bornology.IsBounded E.source :=
    isBounded_source_of_isBounded_target hEi.continuous hTarget
  let O₁ : Opens (X (m+1)) := ⟨E.source,E.open_source⟩
  let O₂ : Opens (X (m+1)) := ⟨E.target,E.open_target⟩
  have hg₁S : SmoothMetric E.source g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun z _ => hg₁.2 z (mem_univ _)⟩
  have hg₂T : SmoothMetric E.target g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono (subset_univ _),fun z _ => hg₂.2 z (mem_univ _)⟩
  apply actual_continuous_metric_rows_equal_of_compact_test_integrals W
    (chartVolume g₂) (fun y => r₁.kernel (x,E.symm y))
    (fun y => r₂.kernel (E x,y))
    ((contDiffOn_metric_volume hg₂).continuousOn.mono (subset_univ _))
    (fun y _ => Real.sqrt_pos.mpr (hg₂.2 y (mem_univ _)).det_pos)
    (r₁.smooth.continuous.comp (continuous_const.prodMk hEi.continuous)).continuousOn
    (r₂.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  intro φ
  let φT : SmoothTest O₂ :=
    { toFun := φ.toFun
      contDiff' := φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport
      tsupport_subset' := φ.tsupport_subset.trans hWT }
  obtain ⟨ψ,F,hψ,hψi,hψSupp,hF,hNorm₂,hNorm₁⟩ :=
    actual_metric_coordinate_transform_compact_test_sources E hE hEi hTarget
      g₁ g₂ hg₁ hg₂ hMetric T hT N₁ N₂ hN₁ hN₂ φT
  have hψU : tsupport ψ.toFun⊆(r₁.U : Set (X (m+1))) := by
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := hψSupp hz
    exact hWiU₁ y (φ.tsupport_subset hy)
  let ψU : SmoothTest r₁.U :=
    { toFun := ψ.toFun
      contDiff' := ψ.contDiff
      hasCompactSupport' := ψ.hasCompactSupport
      tsupport_subset' := hψU }
  let φU : SmoothTest r₂.U :=
    { toFun := φ.toFun
      contDiff' := φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport
      tsupport_subset' := φ.tsupport_subset.trans hWU₂ }
  let fU₁ := compactTestSource r₁.U (D₁.bounded.subset r₁.insideU)
    (localNativeTestMultiplier (Nat.succ_pos m) r₁.U (chartVolume g₁)
      ((contDiffOn_metric_volume hg₁).mono (subset_univ _)) ψU)
  let fU₂ := compactTestSource r₂.U (D₂.bounded.subset r₂.insideU)
    (localNativeTestMultiplier (Nat.succ_pos m) r₂.U (chartVolume g₂)
      ((contDiffOn_metric_volume hg₂).mono (subset_univ _)) φU)
  have hExt₁ :
      sourceExtension (D₁.carrier : Set (X (m+1))) E.source
        E.open_source.measurableSet (N₁ (T F))=
      sourceExtension (D₁.carrier : Set (X (m+1))) (r₁.U : Set (X (m+1)))
        r₁.U.isOpen.measurableSet fU₁ := by
    rw [hNorm₁ hSource]
    apply actual_compact_test_source_extension_eq D₁ O₁ r₁.U hSourceD r₁.insideU
    intro z
    rw [localNativeTestMultiplier_apply,localNativeTestMultiplier_apply]
    rfl
  have hExt₂ :
      sourceExtension (D₂.carrier : Set (X (m+1))) E.target
        E.open_target.measurableSet (N₂ F)=
      sourceExtension (D₂.carrier : Set (X (m+1))) (r₂.U : Set (X (m+1)))
        r₂.U.isOpen.measurableSet fU₂ := by
    rw [hNorm₂]
    apply actual_compact_test_source_extension_eq D₂ O₂ r₂.U hTargetD r₂.insideU
    intro z
    rw [localNativeTestMultiplier_apply,localNativeTestMultiplier_apply]
    rfl
  obtain ⟨f₁,hf₁,hRead₁,hRow₁⟩ := r₁.forward fU₁
  obtain ⟨f₂,hf₂,hRead₂,hRow₂⟩ := r₂.forward fU₂
  rw [←hExt₁] at hRead₁
  rw [←hExt₂] at hRead₂
  have hLocal₁ := actual_local_reading_of_restricted_H1 D₁ O₁ r₁.V hSourceD
    (Q₁ (sourceExtension (D₁.carrier : Set (X (m+1))) E.source
      E.open_source.measurableSet (N₁ (T F)))).val f₁ hRead₁
  have hLocal₂ := actual_local_reading_of_restricted_H1 D₂ O₂ r₂.V hTargetD
    (Q₂ (sourceExtension (D₂.carrier : Set (X (m+1))) E.target
      E.open_target.measurableSet (N₂ F))).val f₂ hRead₂
  have hPot := actual_paired_physical_source_readings_agree E
    (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
    g₁ g₂ hg₁ hg₂ hMetric _ _ (hState F)
    ((r₁.V : Set (X (m+1)))∩E.source)
    ((r₂.V : Set (X (m+1)))∩E.target)
    (r₁.V.isOpen.inter E.open_source) (r₂.V.isOpen.inter E.open_target)
    inter_subset_right inter_subset_right f₁ f₂
    (hf₁.continuous.continuousOn) (hf₂.continuous.continuousOn)
    (hLocal₁.mono (fun z hz hzV => hz hzV.1))
    (hLocal₂.mono (fun z hz hzV => hz hzV.1))
  have hPotential : f₁ x=f₂ (E x) :=
    hPot ⟨hx,⟨hx₂,E.map_source hx.2⟩⟩
  have hPair₁ :
      f₁ x=∫ y,φ y*(chartVolume g₂ y*r₁.kernel (x,E.symm y))
        ∂volume.restrict (W : Set (X (m+1))) := by
    calc
      _ = ∫ z,fU₁ z*r₁.kernel (x,z)
          ∂volume.restrict (r₁.U : Set (X (m+1))) := (hRow₁ x).2.symm
      _ = ∫ z,ψU z*(chartVolume g₁ z*r₁.kernel (x,z))
          ∂volume.restrict (r₁.U : Set (X (m+1))) := by
        apply integral_congr_ae
        filter_upwards [compactTestSource_ae r₁.U (D₁.bounded.subset r₁.insideU)
          (localNativeTestMultiplier (Nat.succ_pos m) r₁.U (chartVolume g₁)
            ((contDiffOn_metric_volume hg₁).mono (subset_univ _)) ψU)] with z hz
        rw [hz,localNativeTestMultiplier_apply]
        ring
      _ = ∫ z,ψ z*(chartVolume g₁ z*r₁.kernel (x,z)) ∂volume.restrict E.source :=
        actual_equal_compact_test_integrals_on_rooms r₁.U O₁ ψU ψ
          (fun _ => rfl) (fun z => chartVolume g₁ z*r₁.kernel (x,z))
      _ = ∫ z,chartVolume g₁ z*(ψ z*r₁.kernel (x,z)) ∂volume.restrict E.source := by
        apply integral_congr_ae
        exact .of_forall (fun _ => by ring)
      _ = ∫ z,chartVolume g₂ z*(φT z*r₁.kernel (x,E.symm z))
          ∂volume.restrict E.target :=
        actual_metric_compact_test_row_pullback_integral E
          ((hE.of_le (by simp)).contDiffOn) g₁ g₂ hg₁S hg₂T hMetric
          ψ φT (fun z => r₁.kernel (x,z)) hψ
      _ = ∫ z,φT z*(chartVolume g₂ z*r₁.kernel (x,E.symm z))
          ∂volume.restrict E.target := by
        apply integral_congr_ae
        exact .of_forall (fun _ => by ring)
      _ = _ := actual_equal_compact_test_integrals_on_rooms O₂ W φT φ
        (fun _ => rfl) (fun z => chartVolume g₂ z*r₁.kernel (x,E.symm z))
  have hPair₂ :
      f₂ (E x)=∫ y,φ y*(chartVolume g₂ y*r₂.kernel (E x,y))
        ∂volume.restrict (W : Set (X (m+1))) := by
    calc
      _ = ∫ z,fU₂ z*r₂.kernel (E x,z)
          ∂volume.restrict (r₂.U : Set (X (m+1))) := (hRow₂ (E x)).2.symm
      _ = ∫ z,φU z*(chartVolume g₂ z*r₂.kernel (E x,z))
          ∂volume.restrict (r₂.U : Set (X (m+1))) := by
        apply integral_congr_ae
        filter_upwards [compactTestSource_ae r₂.U (D₂.bounded.subset r₂.insideU)
          (localNativeTestMultiplier (Nat.succ_pos m) r₂.U (chartVolume g₂)
            ((contDiffOn_metric_volume hg₂).mono (subset_univ _)) φU)] with z hz
        rw [hz,localNativeTestMultiplier_apply]
        ring
      _ = _ := actual_equal_compact_test_integrals_on_rooms r₂.U W φU φ
        (fun _ => rfl) (fun z => chartVolume g₂ z*r₂.kernel (E x,z))
  exact hPair₁.symm.trans (hPotential.trans hPair₂)

end WeightedCalderon.PhysicalExterior
