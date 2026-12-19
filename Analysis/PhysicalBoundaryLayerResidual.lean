module
public import PhysicalLayerCollarTube
public import Proof.CalderonPatch.NativeBoundaryLayerResidual

/-! Actual signed metric residuals in the constructed PHYSICAL normal chart.
The compact tube/bump is constructed before every frequency, amplitude,
profile order and positive scale. The attributed pinned metric residual
proof derives its Taylor and polynomial-profile budgets from the actual
smooth metric; none is supplied as a certificate. This is a pointwise
coordinate-Laplacian result, not yet physical conductivity forcing/L2,
trial energy asymptotics, metric-jet determination or raw DN initialization.
New Codex AI assembly retaining the OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc residual proof and attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_physical_normal_layer_residual_family
    {O : Set (Space (m+1))} (hO : IsOpen O)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric O g)
    (hN : CalderonPatch.HasNormalMetricBlock 0 g O) :
    let U : Set (Space m) := (fun y => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' O
    ∀ (K : Set (Space m)),IsCompact K → K ⊆ U →
      ∃ η : ContDiffBump (0 : ℝ),
        K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' O ∧
        ∀ (ξ : Fin m → ℝ) (hξ : ξ≠0) (a : Space m → ℂ),
          ContDiffOn ℝ ∞ a U → (∀ y∉K,a y=0) → ∀ M : ℕ,
          let hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U O :=
            fun _ hy => hy
          let B := boundaryLayerCoefficientsOfMetric hO g hg hFace ξ hξ
          ∃ C : ℝ,0≤C ∧ ∀ y∈K,∀ t∈Icc 0 η.rOut,∀ h : ℝ,0<h → h≤1 →
            let z := signedLayerCoordinates (y,t)
            let V := B.finiteWave a η M h
            ‖(h : ℂ)^2 * (⟨-CalderonN.laplace g (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm) z,
              -CalderonN.laplace g (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm) z⟩ : ℂ)‖
              ≤ C*h^(M+1) := by
  let U : Set (Space m) := (fun y => signedLayerCoordinates (y,(0 : ℝ))) ⁻¹' O
  have hU : IsOpen U := hO.preimage
    (signedLayerCoordinates.continuous.comp (continuous_id.prodMk continuous_const))
  have hFace : MapsTo (fun y : Space m => signedLayerCoordinates (y,(0 : ℝ))) U O :=
    fun _ hy => hy
  dsimp only
  intro K hK hKU
  obtain ⟨η,hTube,_⟩ := exists_physical_signed_layer_collar_bump hO hK (fun y hy => hFace (hKU hy))
  refine ⟨η,hTube,?_⟩
  intro ξ hξ a ha ha0 M
  have hRect : K ×ˢ Icc 0 η.rOut ⊆ signedLayerCoordinates ⁻¹' O := by
    intro z hz
    exact hTube ⟨hz.1,⟨(neg_nonpos.mpr η.rOut_pos.le).trans hz.2.1,hz.2.2⟩⟩
  exact exists_signed_finiteWave_laplace_bound hO g hg hN hU hFace ξ hξ hK hKU a ha ha0 η hRect M

end WeightedCalderon.GreenSource
