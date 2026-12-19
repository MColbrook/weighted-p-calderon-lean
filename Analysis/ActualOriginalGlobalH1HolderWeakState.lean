module
public import ActualOriginalGlobalH1AffineWeakState
/-! The source-only original H1 affine state retains the genuine common ambient
C1 Holder representative. Native base and gradient uniqueness identify that
representative with the SAME global state and preserve its original all-H10
weighted equation. No regularity certificate or H10/W0,1,p inclusion is assumed.
Reuse: independently reviewed OriginalClosedDomainScalarExtension and
ActualOriginalGlobalH1AffineWeakState, PDEAtlas/Mathlib; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_original_actual_global_H1_affine_holder_weak_state {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p) (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1))
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    ∃ (F : Space (m+1) → ℝ) (β C : ℝ≥0)
      (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))),
      0 < β ∧ β < 1 ∧ ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith C β (fderiv ℝ F) ∧
      EqOn F f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
      F =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] u ∧
      gradient F =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] g ∧
      (wkpBaseCoordinateCLM U : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] F ∧
      (wkpGradientCLM U : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient F ∧
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] f0 ∧
      (wkpGradientCLM G : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient f0 ∧
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) ∧
      ∀ V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (fun x => ⟪flux p (γ x) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ)
          (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
        (∫ x,⟪flux p (γ x) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ
          ∂SobolevSpace.domainMeasure (m+1) D.carrier)=0 := by
  obtain ⟨F0,U,G,_,_,hF0u,hF0g,hUF0,hUG0,hG,hGG,hTrace,hWeak⟩ :=
    exists_original_actual_global_H1_affine_weak_state D hn p hp γ hγ f0 hf0 u g hu ht
  obtain ⟨F,β,C,M,N,hβ0,hβ1,hF,hFc,hHolder,_,_,hBoundary,hAny⟩ :=
    exists_original_weight_actual_closed_domain_scalar_C1_holder_extension
      D hn p hp γ hγ f0 hf0
  obtain ⟨hFu,hFg⟩ := hAny u g hu ht
  exact ⟨F,β,C,U,G,hβ0,hβ1,hF,hFc,hHolder,hBoundary,hFu,hFg,
    hUF0.trans (hF0u.trans hFu.symm),hUG0.trans (hF0g.trans hFg.symm),
    hG,hGG,hTrace,hWeak⟩

end WeightedCalderon.CriticalRegularity
