module
public import ActualCompactAccessibleW1pAnchoredH1
public import BoundaryJoinedBackgroundBounds
public import ObservationUniformFluxEllipticity
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! The SAME prescribed physical observation domain has the literal anchored
H1 estimate and original-tensor ellipticity. Numeric data are constructed from
the original positive weight/closed continuous background. The actual canonical
ambient reader is restricted, preserving BOTH real graph readings and the
zero exterior value. No new Poincare tree or reader certificate is assumed.
Codex AI; closed anchored all-W01p construction and
PDEAtlas norm-contracting genuine graph restriction reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open EllipticPdes MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open scoped ENNReal Sobolev Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

/-- Full rough-state observation at V. Every graph below is the literal
restriction of the SAME actual canonical zero-extended reader, not an
existentially interchangeable H1 realization. -/
def HasCanonicalWeightedH1Observation
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : X → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (a : X → X) (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (V : Set X) (hV : IsOpen V) : Prop :=
  let b := actualContinuousSourceBounds D p gamma a hgamma ha
  ∃ (O : Set X) (hO : IsOpen O) (hVO : V ⊆ O) (delta B : ℝ),
    0 < delta ∧ 0 < B ∧ closure V ⊆ O ∧
    (∀ x ∈ V, delta ≤ ‖a x‖) ∧
    0 < b.lower * delta ^ (p - 2) ∧
    (∀ x ∈ V, ∀ v : X,
      (b.lower * delta ^ (p - 2)) * ‖v‖ ^ 2 ≤
        ⟪v, WeightedCalderon.fluxDerivative p (gamma x) (a x) v⟫_ℝ) ∧
    ∀ U : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set X),
      let R := localH1Representative D b.upper hp b.upper_nonneg gamma a
        b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp O hO
        (graphEmbeddingL D b.upper hp b.upper_nonneg gamma a
          b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp U)
      let W := restrictCLM hV.measurableSet hVO R
      ‖W‖ ≤ B * Real.sqrt (∫ x, ‖tensorSqrt p (gamma x) (a x)
        (DirichletGraph.vectorGradient U x)‖^2 ∂domainMeasure D.carrier) ∧
      (wkpBaseCoordinateCLM W : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) V] (W1p0.fnL U : X → ℝ) ∧
      (wkpGradientCLM W : X → X)
        =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (DirichletGraph.vectorGradient U : X → X) ∧
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) O,
        x ∉ D.carrier → wkpBaseCoordinateCLM R x = 0)

theorem actual_canonical_weighted_H1_observation
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : X → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (a : X → X) (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (V : Set X) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVA : closure V ⊆ Accessibility.exteriorAccessible D.carrier a)
    (hVD : V ⊆ (D.carrier : Set X)) :
    HasCanonicalWeightedH1Observation D hp gamma hgamma a ha V hV := by
  let b := actualContinuousSourceBounds D p gamma a hgamma ha
  obtain ⟨delta, hdelta, O, hO, hclVO, _hOc, _hOA, hBand, B, hB, hStates⟩ :=
    exists_actual_compact_anchored_H1_observation_all_original_W1p0
      D b.upper hp b.upper_nonneg gamma a b.weight_measurable
      b.weight_nonneg b.weight_upper b.field_memLp
      b.lower b.radius b.lower_pos b.radius_pos b.field_measurable
      b.weight_lower_point b.weight_upper_point b.field_upper_point
      (closure V) hVc hVA
  have hVO : V ⊆ O := subset_closure.trans hclVO
  have hbandV (x : X) (hx : x ∈ V) : delta ≤ ‖a x‖ :=
    hBand x ⟨hVD hx, hVO hx⟩
  have hEll := uniform_flux_derivative_lower_bound_on_band V p b.lower delta
    hp b.lower_pos hdelta gamma a (fun x hx => b.weight_lower_point x (hVD hx)) hbandV
  refine ⟨O, hO, hVO, delta, B, hdelta, hB, hclVO, hbandV, hEll.1, hEll.2, ?_⟩
  intro U
  let R := localH1Representative D b.upper hp b.upper_nonneg gamma a
    b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp O hO
    (graphEmbeddingL D b.upper hp b.upper_nonneg gamma a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp U)
  let W := restrictCLM hV.measurableSet hVO R
  obtain ⟨hNorm, hBase, hGrad, hZero⟩ := hStates U
  have hsub : V ⊆ (D.carrier : Set X) ∩ O := fun x hx => ⟨hVD hx, hVO hx⟩
  have hBaseV : (wkpBaseCoordinateCLM R : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V] (W1p0.fnL U : X → ℝ) :=
    ae_mono (Measure.restrict_mono_set volume hsub) hBase
  have hGradV : (wkpGradientCLM R : X → X)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V]
        (DirichletGraph.vectorGradient U : X → X) :=
    ae_mono (Measure.restrict_mono_set volume hsub) hGrad
  have hBaseRestr : (wkpBaseCoordinateCLM W : X → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) V] wkpBaseCoordinateCLM R := by
    simpa only [wkpBaseCoordinateCLM_apply] using
      restrictCLM_apply_ae hV.measurableSet hVO R (baseIndex (m+1) 1)
  have hGradRestr := wkpGradientCLM_restrictCLM_ae hV.measurableSet hVO R
  exact ⟨(norm_restrictCLM_apply_le hV.measurableSet hVO R).trans hNorm,
    hBaseRestr.trans hBaseV, hGradRestr.trans hGradV, hZero⟩

end WeightedCalderon.ObservationGeometry
