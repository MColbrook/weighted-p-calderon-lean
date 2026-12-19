module

public import Proof.CalderonPatch.OffPoleJetHarmonic
public import Proof.CalderonPatch.SecondJetIntegral
public import NativeGreenHarmonicKernel

/-! Purely local Euclidean parameter-jet harmonicity from a GENUINE OffDiagonalHarmonicKernel.
No fixed-pole L1 assumption is present; NativeGreenHarmonicKernel derives this actual interface from the original native distribution law. Actual open off-diagonal rectangles and actual local Green harmonicity discharge
the pinned harmonic-family theorem. No manifold, global Dirichlet inverse,
NativeInverseRegularity record, supplied parameter-harmonicity or UCP premise.
The jet-functional version evaluates the actual value/gradient/symmetric-Hessian
jet in the pole parameter. Dimension two is retained.
Adaptation: Codex AI from LocalGreenParameterJets by Codex AI. Reuses pinned BSD-3-Clause OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc, OffPoleJetHarmonic,
SecondJetIntegral and GreenWeak. The local rectangle/gluing proof adapts its
GreenParameterJetOffPole argument while discharging harmonicity directly from
the local Euclidean OffDiagonalHarmonicKernel instead of global manifold/Dirichlet data. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open CalderonN (X I MetricField SmoothMetric Harmonic parameterSecondOrder)
open scoped ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} [NeZero n]
variable {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    (hg : SmoothMetric Ω g) {G : X n × X n → ℝ} (hG : OffDiagonalHarmonicKernel Ω g G)
    (z : X n) (hz : z ∈ Ω)

include hΩ hg hG hz in
 theorem offDiagonal_harmonic_parameterSecondOrder_off_pole
    (a : I n → I n → ℝ) (b : I n → ℝ) (c : ℝ) :
    Harmonic (Ω \ {z}) g
      (fun x => parameterSecondOrder a b c (fun y => G (x,y)) z) := by
  let w : X n → ℝ := fun x => parameterSecondOrder a b c (fun y => G (x,y)) z
  have hLocal (x : X n) (hx : x ∈ Ω \ {z}) :
      ∃ U : Set (X n), ∃ hU : IsOpen U, x ∈ U ∧ Harmonic U g w := by
    have hne : x ≠ z := fun he ↦ hx.2 (mem_singleton_iff.mpr he)
    obtain ⟨U,V,hU,hxU,hV,hzV,hUV⟩ :=
      mem_nhds_prod_iff'.mp ((CalderonN.isOpen_offDiagonal hΩ).mem_nhds ⟨hx.1,hz,hne⟩)
    have hUΩ : U ⊆ Ω := fun y hy ↦ (hUV (show (y,z) ∈ U ×ˢ V from ⟨hy,hzV⟩)).1
    have hVΩ : V ⊆ Ω := fun y hy ↦ (hUV (show (x,y) ∈ U ×ˢ V from ⟨hxU,hy⟩)).2.1
    have hH (s : X n) (hs : s ∈ V) : Harmonic U g (fun y => G (y,s)) := by
      have hUS : U ⊆ Ω \ {s} := fun y hy ↦
        ⟨(hUV (show (y,s) ∈ U ×ˢ V from ⟨hy,hs⟩)).1,fun he ↦ (hUV (show (y,s) ∈ U ×ˢ V from ⟨hy,hs⟩)).2.2 (mem_singleton_iff.mp he)⟩
      have h := hG.harmonic_left hΩ hg (hVΩ hs)
      exact ⟨h.1.mono hUS,fun y hy ↦ h.2 y (hUS hy)⟩
    have hJoint : ContDiffOn ℝ ∞
        (Function.uncurry (fun x y => G (x,y))) (U ×ˢ V) := by
      exact hG.1.mono hUV
    exact ⟨U,hU,hxU,CalderonPatch.harmonic_parameterSecondOrder hU hV
      ⟨fun i j ↦ (hg.1 i j).mono hUΩ,fun y hy ↦ hg.2 y (hUΩ hy)⟩
      hJoint hH hzV a b c⟩
  refine ⟨fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · obtain ⟨U,hU,hxU,hH⟩ := hLocal x hx
    exact (hH.1.contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt
  · obtain ⟨U,hU,hxU,hH⟩ := hLocal x hx
    exact hH.2 x hxU

 def offDiagonalParameterJet
    (D : CalderonPatch.ScalarSecondJet n →ₗ[ℝ] ℝ) (x : X n) : ℝ := by
  classical
  exact if hx : x ∈ Ω \ {z} then
    D (CalderonPatch.smoothSecondJet (hΩ.sdiff isClosed_singleton)
      ⟨hz,fun he ↦ hx.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp he).symm)⟩
      (fun y => G (x,y)) (hG.harmonic_right hΩ hg hx.1).1)
    else 0

 theorem offDiagonal_harmonic_parameterJet
    (D : CalderonPatch.ScalarSecondJet n →ₗ[ℝ] ℝ) :
    Harmonic (Ω \ {z}) g (offDiagonalParameterJet hΩ hg hG z hz D) := by
  obtain ⟨a,b,c,hD⟩ := CalderonPatch.exists_parameterSecondOrder_for_jetFunctional D
  have hEq : EqOn (offDiagonalParameterJet hΩ hg hG z hz D)
      (fun x => parameterSecondOrder a b c (fun y => G (x,y)) z) (Ω \ {z}) := by
    intro x hx
    dsimp only [offDiagonalParameterJet]
    rw [dite_eq_left hx]
    exact hD (hΩ.sdiff isClosed_singleton)
      ⟨hz,fun he ↦ hx.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp he).symm)⟩
      (fun y => G (x,y)) (hG.harmonic_right hΩ hg hx.1).1
  have hH := offDiagonal_harmonic_parameterSecondOrder_off_pole hΩ hg hG z hz a b c
  refine ⟨hH.1.congr hEq,fun x hx ↦ ?_⟩
  exact (CalderonN.laplace_congrOn (hΩ.sdiff isClosed_singleton)
    (fun _ _ ↦ rfl) hEq hx).trans (hH.2 x hx)

end WeightedCalderon.GreenSource
end
