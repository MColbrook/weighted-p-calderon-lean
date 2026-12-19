module
public import PhysicalFiniteLayerBoundaryTrace
public import PhysicalComplexTrialComponents

/-! Equality of actual compact ambient functions on the physical frontier
implies equality in the genuine physical H1/2 trace graph. Applying it to
the proved layer/frontier identity identifies BOTH real trial traces with
the actual measured chart-wave data. No trace range/equality or ambient
background regularity certificate is supplied. New Codex AI
Codex AI; actual trace injectivity/classical values and
Hausdorff surface measure retain their prior attributed constructions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.BoundaryRapid
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_compact_fractionalTrace_eq_of_eqOn_frontier
    (D : SmoothBoundedDomain (m+1))
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (heq : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (m+1))))) :
    physicalFractionalTraceTwo D (compactBoundaryLift D φ)=
      physicalFractionalTraceTwo D (compactBoundaryLift D ψ) := by
  apply physicalBoundaryValueTwo_injective D
  apply Lp.ext
  have hf : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m+1))),
      x∈frontier (D.carrier : Set (Space (m+1))) := by
    simpa [surfaceMeasure] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        (isClosed_frontier (s := (D.carrier : Set (Space (m+1))))).measurableSet)
  filter_upwards [compactBoundaryFractionalTrace_value_ae D φ,
    compactBoundaryFractionalTrace_value_ae D ψ,hf] with x hφ hψ hx
  exact hφ.trans ((heq hx).trans hψ.symm)

theorem physical_finite_layer_fractionalTrace_eq_chart_waveDatum
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (he : ContDiff ℝ ∞ (fun x => (B.chart i) x))
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hT : Ψ.target ⊆ (B.chart i).source)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    (hface : ∀ y : Space m,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source →
      Ψ (signedLayerCoordinates (y,(0 : ℝ)))=(B.chart i).symm (flatEmbedding y))
    {U : Set (Space m)} {ξ : Fin m → ℝ} (Cfs : BoundaryLayerCoefficients ξ U)
    (K : Set (Space m)) (hKs : ∀ y∈K,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source)
    (hKp : K ⊆ @chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i)
    (a : Space m → ℂ) (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y∉K,a y=0)
    (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ (B.chart i).source)
    (hamp : @physicalChartWaveAmplitude m (D.carrier : Set (Space (m+1))) B i ρ.toFun a=a)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ))
    (hφ : φ.toFun=physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm))
    (L : ℂ →L[ℝ] ℝ) :
    physicalFractionalTraceTwo D (compactBoundaryLift D (physicalComplexTrialComponent φ L))=
      physicalChartWaveDatum D B i he ρ a ha (WithLp.toLp 2 ξ) h L := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  have hfront : EqOn φ.toFun (physicalChartComplexWave i ρ.toFun a (WithLp.toLp 2 ξ) h)
      (frontier (D.carrier : Set (Space (m+1)))) := by
    rw [hφ]
    exact physical_finite_layer_eq_chart_wave_on_frontier D.carrier.isOpen i Ψ hT hside hface
      Cfs K hKs hKp a ha0 ρ.toFun hρ hamp η M h
  apply physical_compact_fractionalTrace_eq_of_eqOn_frontier D
  intro x hx
  change L (φ.toFun x)=L (physicalChartComplexWave i ρ.toFun a (WithLp.toLp 2 ξ) h x)
  exact congrArg L (hfront hx)

end WeightedCalderon.GreenSource
