module
public import PhysicalComplexTrialComponents
public import Proof.CalderonPatch.BoundaryWaveFace
public import Proof.CalderonN.ChartGeometry

/-! The literal real/imaginary normal pairing of an ACTUAL compact
physical finite layer equals the genuine finite trace-coefficient
polynomial. The joint smoothness needed by the pinned normal derivative
identity is derived from real compact amplitude support, and weak germs
identify the derivatives of the actual physical trial readout. No trace
coefficient, derivative matching or energy expansion is assumed.
New Codex AI; attributed BSD-3-Clause pinned
BoundaryWaveFace/finite-profile proofs and actual physical component
calculus are reused. The physical metric density enters separately via
the actual normal-box Green identity. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalFiniteFaceDim : NeZero (m+1) := ⟨by omega⟩

theorem physical_finite_layer_face_normal_pairing
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    {U : Set (Space m)} (hU : IsOpen U) {ξ : Fin m → ℝ}
    (B : BoundaryLayerCoefficients ξ U) {K : Set (Space m)}
    (hK : IsClosed K) (hKU : K⊆U)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) {h : ℝ} (hh : h≠0)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ))
    (hRead : ∀ z∈Ψ.source,φ.toFun (Ψ z)=B.finiteWave a η M h (signedLayerCoordinates.symm z))
    (y : Space m) (hy : signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source) :
    let z := signedLayerCoordinates (y,(0 : ℝ))
    h*((φ.toFun (Ψ z)).re*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.reCLM).toFun ∘ Ψ) z+
      (φ.toFun (Ψ z)).im*
        CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ Complex.imCLM).toFun ∘ Ψ) z)=
      ∑ j ∈ Finset.range (M+1),h^j*((starRingEnd ℂ) (a y)*B.traceCoefficient a j y).re := by
  let V := B.finiteWave a η M h
  let z := signedLayerCoordinates (y,(0 : ℝ))
  have hV : ContDiff ℝ ∞ V := B.finiteWave_contDiff hU hK hKU a ha ha0 η η.contDiff M h
  have hL (L : ℂ →L[ℝ] ℝ) :
      EqOn ((physicalComplexTrialComponent φ L).toFun ∘ Ψ)
        (L ∘ V ∘ signedLayerCoordinates.symm) Ψ.source := by
    intro x hx
    exact congrArg L (hRead x hx)
  have hD (L : ℂ →L[ℝ] ℝ) :
      CalderonN.coordDeriv 0 ((physicalComplexTrialComponent φ L).toFun ∘ Ψ) z=
        L (deriv (fun t => V (y,t)) 0) := by
    rw [CalderonN.eqOn_coordDeriv Ψ.open_source (hL L) 0 hy]
    change CalderonN.coordDeriv 0 (L ∘ V ∘ signedLayerCoordinates.symm)
      (signedLayerCoordinates (y,(0 : ℝ)))=_
    rw [signedLayerCoordinates_face]
    exact coordDeriv_wave_face hV L y
  have hv : φ.toFun (Ψ z)=V (y,(0 : ℝ)) := by
    simpa only [z,V,signedLayerCoordinates.symm_apply_apply] using hRead z hy
  change h*((φ.toFun (Ψ z)).re*_+(φ.toFun (Ψ z)).im*_)=_
  rw [hv,hD Complex.reCLM,hD Complex.imCLM]
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply] using B.finiteWave_face_normalPairing a η M hh y

end WeightedCalderon.GreenSource
