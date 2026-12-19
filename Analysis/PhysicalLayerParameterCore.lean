module
public import PhysicalLayerWavePhase

/-! The TRUE common amplitude window is the intersection of the normal
face source and the original source-atlas parameter domain. It is open,
contains the actual physical center, and two metrics' such windows have
one common open core. One genuine compact physical cutoff then realizes
each compact amplitude before every frequency/order/scale. No equality
of separately chosen atlases or desired trace/collar certificate is used.
New Codex AI; attributed finite-atlas geometry,
compact separation and exact-amplitude proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

def physicalLayerParameterCore (i : Fin A.N)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))) : Set (Space m) :=
  (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' Ψ.source ∩
    chartBoundaryParameterDomain (m := m) (Ω := Ω) i

theorem isOpen_physicalLayerParameterCore (i : Fin A.N)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))) :
    IsOpen (physicalLayerParameterCore i Ψ) := by
  exact (Ψ.open_source.preimage (signedLayerCoordinates.continuous.comp
    (continuous_id.prodMk continuous_const))).inter (isOpen_chartBoundaryParameterDomain i)

theorem physicalLayerParameterCore_contains_center (i : Fin A.N)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (P : Space (m+1)) (hPs : P∈(A.chart i).source) (hPb : P∈frontier Ω)
    (hface : signedLayerCoordinates (flatProjection ((A.chart i) P),(0 : ℝ))∈Ψ.source) :
    flatProjection ((A.chart i) P)∈physicalLayerParameterCore i Ψ := by
  refine ⟨hface,?_⟩
  have hlast : (A.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  change flatEmbedding (flatProjection ((A.chart i) P))∈(A.chart i).target
  rw [flatEmbedding_flatProjection_of_last_eq_zero hlast]
  exact (A.chart i).map_source hPs

theorem exists_physicalLayer_common_parameter_window (i : Fin A.N)
    (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (P : Space (m+1)) (hPs : P∈(A.chart i).source) (hPb : P∈frontier Ω)
    (h₁ : signedLayerCoordinates (flatProjection ((A.chart i) P),(0 : ℝ))∈Ψ₁.source)
    (h₂ : signedLayerCoordinates (flatProjection ((A.chart i) P),(0 : ℝ))∈Ψ₂.source) :
    ∃ U : Set (Space m),IsOpen U ∧ flatProjection ((A.chart i) P)∈U ∧
      U⊆physicalLayerParameterCore i Ψ₁ ∧ U⊆physicalLayerParameterCore i Ψ₂ := by
  refine ⟨physicalLayerParameterCore i Ψ₁ ∩ physicalLayerParameterCore i Ψ₂,
    (isOpen_physicalLayerParameterCore i Ψ₁).inter (isOpen_physicalLayerParameterCore i Ψ₂),
    ⟨physicalLayerParameterCore_contains_center i Ψ₁ P hPs hPb h₁,
      physicalLayerParameterCore_contains_center i Ψ₂ P hPs hPb h₂⟩,
    inter_subset_left,inter_subset_right⟩

theorem exists_physicalLayer_core_amplitude_cutoff (i : Fin A.N)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (a : Space m → ℂ) (hca : HasCompactSupport a)
    (hs : tsupport a⊆physicalLayerParameterCore i Ψ) :
    ∃ ρ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℝ),
      tsupport ρ.toFun⊆(A.chart i).source ∧ physicalChartWaveAmplitude i ρ.toFun a=a := by
  obtain ⟨ρ,hρ,hamp,_⟩ := exists_physical_chart_cutoff_wave_exact_amplitude i a hca
    (fun y hy => (hs hy).2)
  exact ⟨ρ,hρ,hamp⟩

end WeightedCalderon.GreenSource
