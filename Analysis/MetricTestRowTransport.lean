module
public import PairedPhysicalSourceReadings
public import ActualKernelTensorUniqueness
/-! Literal metric-density row transport and genuine row uniqueness from
ALL compact tests. Actual physical measure change retains the volume factors,
and true function-distribution injectivity plus open-room continuity yields
pointwise equality. No boundary Lp evaluation, pole L2 or supplied row
equality is used. Codex AI; attributed actual metric
Jacobian/density proofs and Mathlib/PDEAtlas distribution injectivity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_metric_volume_integral_density
    (O : Opens (X n)) (g : MetricField n) (hg : SmoothMetric (O : Set (X n)) g)
    (f : X n→ℝ) :
    (∫ x,f x ∂metricVolumeMeasure (O : Set (X n)) g)=
      ∫ x,chartVolume g x*f x ∂volume.restrict (O : Set (X n)) := by
  have hρ := (chartVolume_aemeasurable O.isOpen g hg).ennreal_ofReal
  have hFinite : ∀ᵐ x ∂volume.restrict (O : Set (X n)),
      ENNReal.ofReal (chartVolume g x)<(∞ : ENNReal) :=
    .of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [metricVolumeMeasure,integral_withDensity_eq_integral_toReal_smul₀ hρ hFinite]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0≤chartVolume g x from Real.sqrt_nonneg _),
    smul_eq_mul]

theorem actual_metric_compact_test_row_pullback_integral
    (E : OpenPartialHomeomorph (X n) (X n)) (hE : ContDiffOn ℝ 1 E E.source)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (ψ φ w : X n→ℝ) (hTest : ∀ x∈E.source,ψ x=φ (E x)) :
    (∫ x,chartVolume g₁ x*(ψ x*w x) ∂volume.restrict E.source)=
      ∫ y,chartVolume g₂ y*(φ y*w (E.symm y)) ∂volume.restrict E.target := by
  have hDensity₁ := actual_metric_volume_integral_density
    ⟨E.source,E.open_source⟩ g₁ hg₁ (fun x => ψ x*w x)
  have hDensity₂ := actual_metric_volume_integral_density
    ⟨E.target,E.open_target⟩ g₂ hg₂ (fun y => φ y*w (E.symm y))
  have hChange := actual_metric_volume_integral_local_pullback
    E hE g₁ g₂ hg₁ hg₂ hMetric (fun y => φ y*w (E.symm y))
  have hSource : ∀ᵐ x ∂metricVolumeMeasure E.source g₁,x∈E.source :=
    (withDensity_absolutelyContinuous (volume.restrict E.source)
      (fun x => ENNReal.ofReal (chartVolume g₁ x))).ae_le
        (ae_restrict_mem E.open_source.measurableSet)
  apply hDensity₁.symm.trans
  apply Eq.trans ?_ (hChange.trans hDensity₂)
  apply integral_congr_ae
  filter_upwards [hSource] with x hx
  rw [hTest x hx,E.left_inv hx]

theorem actual_continuous_metric_rows_equal_of_compact_test_integrals
    (W : Opens (X n)) (ρ k₁ k₂ : X n→ℝ)
    (hρ : ContinuousOn ρ (W : Set (X n)))
    (hPositive : ∀ x∈(W : Set (X n)),0<ρ x)
    (hk₁ : ContinuousOn k₁ (W : Set (X n)))
    (hk₂ : ContinuousOn k₂ (W : Set (X n)))
    (hPair : ∀ φ : SmoothTest W,
      (∫ x,φ x*(ρ x*k₁ x) ∂volume.restrict (W : Set (X n)))=
        ∫ x,φ x*(ρ x*k₂ x) ∂volume.restrict (W : Set (X n))) :
    EqOn k₁ k₂ (W : Set (X n)) := by
  let H₁ := fun x => ρ x*k₁ x
  let H₂ := fun x => ρ x*k₂ x
  have hli₁ : LocallyIntegrableOn H₁ (W : Set (X n))
      (volume.restrict (W : Set (X n))) :=
    (hρ.mul hk₁).locallyIntegrableOn W.isOpen.measurableSet
  have hli₂ : LocallyIntegrableOn H₂ (W : Set (X n))
      (volume.restrict (W : Set (X n))) :=
    (hρ.mul hk₂).locallyIntegrableOn W.isOpen.measurableSet
  have hDistribution :
      Distribution.ofFun W H₁ (volume.restrict (W : Set (X n))) ⊤=
      Distribution.ofFun W H₂ (volume.restrict (W : Set (X n))) ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply hli₁,Distribution.ofFun_apply hli₂]
    simpa only [smul_eq_mul,H₁,H₂] using hPair φ
  have hRaw := Distribution.ofFun_injective hli₁ hli₂ hDistribution
  have hAE : H₁=ᵐ[volume.restrict (W : Set (X n))] H₂ := by
    simpa only [Measure.restrict_restrict W.isOpen.measurableSet,inter_self] using hRaw
  have hEq := Measure.eqOn_open_of_ae_eq hAE W.isOpen (hρ.mul hk₁) (hρ.mul hk₂)
  intro x hx
  exact mul_left_cancel₀ (hPositive x hx).ne' (hEq hx)

end WeightedCalderon.PhysicalExterior
