module
public import PhysicalLayerWavePhase

/-! Global physical-boundary equality of the actual normal-layer zero
extension and the actual measured chart wave. Both are genuine formulas:
finiteWave_face supplies the layer trace and actual frontier/face geometry
handles EVERY boundary point, including outside the normal chart. The
amplitude lies in the TRUE intersection of the normal face and the original
atlas parameter domain. No desired trace, H1 readout or boundary smoothness
certificate is introduced. New Codex AI; the prior
attributed finite-wave, atlas and compact-cutoff proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.BoundaryRapid
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem physical_finite_layer_eq_chart_wave_on_frontier
    (hΩ : IsOpen Ω) (i : Fin A.N)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hT : Ψ.target ⊆ (A.chart i).source)
    (hside : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0 < z 0)
    (hface : ∀ y : Space m,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source →
      Ψ (signedLayerCoordinates (y,(0 : ℝ)))=(A.chart i).symm (flatEmbedding y))
    {U : Set (Space m)} {ξ : Fin m → ℝ} (Cfs : BoundaryLayerCoefficients ξ U)
    (K : Set (Space m))
    (hKs : ∀ y∈K,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source)
    (hKp : K ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i)
    (a : Space m → ℂ) (ha0 : ∀ y∉K,a y=0)
    (ρ : Space (m+1) → ℝ) (hρ : tsupport ρ ⊆ (A.chart i).source)
    (hamp : physicalChartWaveAmplitude i ρ a=a)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) :
    EqOn (physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm))
      (physicalChartComplexWave i ρ a (WithLp.toLp 2 ξ) h) (frontier Ω) := by
  let F := physicalChartZeroExtension Ψ (Cfs.finiteWave a η M h ∘ signedLayerCoordinates.symm)
  have hF (y : Space m) (hy : signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source) :
      F (Ψ (signedLayerCoordinates (y,(0 : ℝ))))=
        complexBoundaryWave a (WithLp.toLp 2 ξ) h y := by
    dsimp only [F]
    rw [physicalChartZeroExtension_on_chart Ψ _ hy]
    simp only [Function.comp_apply,signedLayerCoordinates.symm_apply_apply]
    rw [Cfs.finiteWave_face a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)) M h y]
    exact physical_tangential_wave_eq_boundary_wave ξ h a y
  have hPhi (y : Space m) (hy : y∈chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
      physicalChartComplexWave i ρ a (WithLp.toLp 2 ξ) h
        ((A.chart i).symm (flatEmbedding y))=complexBoundaryWave a (WithLp.toLp 2 ξ) h y := by
    have hb := physicalChartComplexWave_pullback i ρ a (WithLp.toLp 2 ξ) h y hy
    rw [hamp] at hb
    exact hb
  intro x hxb
  change F x=_
  by_cases hxB : x∈(A.chart i).source
  · let y : Space m := flatProjection ((A.chart i) x)
    have hlast : (A.chart i) x (Fin.last m)=0 := by
      simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hxB).2 hxb
    have hflat : flatEmbedding y=(A.chart i) x :=
      flatEmbedding_flatProjection_of_last_eq_zero hlast
    have hyp : y∈chartBoundaryParameterDomain (m := m) (Ω := Ω) i := by
      change flatEmbedding y∈(A.chart i).target
      rw [hflat]
      exact (A.chart i).map_source hxB
    have hxPhi : (A.chart i).symm (flatEmbedding y)=x := by
      rw [hflat]
      exact (A.chart i).left_inv hxB
    have hR := hPhi y hyp
    rw [hxPhi] at hR
    rw [hR]
    by_cases hyK : y∈K
    · have hyS := hKs y hyK
      have hxPsi : Ψ (signedLayerCoordinates (y,(0 : ℝ)))=x := (hface y hyS).trans hxPhi
      rw [← hxPsi]
      exact hF y hyS
    · have haz := ha0 y hyK
      simp only [complexBoundaryWave,haz,mul_zero]
      by_cases hxT : x∈Ψ.target
      · obtain ⟨z,hzS,hzx⟩ := physical_normal_chart_frontier_is_face Ω hΩ Ψ hside x ⟨hxT,hxb⟩
        have hzK : z∉K := by
          intro hz
          have hze : flatEmbedding z=(A.chart i) x := by
            calc
              flatEmbedding z=(A.chart i) ((A.chart i).symm (flatEmbedding z)) :=
                ((A.chart i).right_inv (hKp hz)).symm
              _=(A.chart i) (Ψ (signedLayerCoordinates (z,(0 : ℝ)))) :=
                congrArg (A.chart i) (hface z hzS).symm
              _=(A.chart i) x := congrArg (A.chart i) hzx
          have hzy : z=y := by
            simpa only [flatProjection_flatEmbedding] using congrArg flatProjection hze
          exact hyK (hzy ▸ hz)
        rw [← hzx,hF z hzS]
        simp only [complexBoundaryWave,ha0 z hzK,mul_zero]
      · simp [F,physicalChartZeroExtension,hxT]
  · have hxT : x∉Ψ.target := fun hx => hxB (hT hx)
    have hzρ : ρ x=0 := image_eq_zero_of_notMem_tsupport (fun hx => hxB (hρ hx))
    simp [F,physicalChartZeroExtension,hxT,physicalChartComplexWave,hzρ]

end WeightedCalderon.GreenSource
