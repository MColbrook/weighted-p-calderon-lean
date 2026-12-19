module

public import CollarReadoutCutoff

/-! A genuinely constructed bounded H10 collar-localization operator for every
actual dense-test local H1 readout. H10 membership is the preceding proved
conclusion, not a certificate field. This preserves zero physical boundary
trace even when the observation window crosses the boundary.
Author: Codex AI; actual PDEAtlas zero trace and Mathlib
continuous-linear codomain restriction are reused with attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutoffReadoutH10
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    E →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))) :=
  ContinuousLinearMap.codRestrict (cutoffReadoutH1 D V hV ψ hψ I)
    (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule
    (fun z => cutoffReadoutH1_mem_H10 D V hV ψ hψ e he I hi z)

theorem cutoffReadoutH10_coe
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : E) :
    (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
      H¹((D.carrier : Set (Space (m+1))))) =
      cutoffReadoutH1 D V hV ψ hψ I z := rfl

theorem cutoffReadoutH10_base
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : E) :
    (wkpBaseCoordinateCLM
      (cutoffReadoutH10 D V hV ψ hψ e he I hi z :
        H¹((D.carrier : Set (Space (m+1))))) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ψ.toFun x * wkpBaseCoordinateCLM (I z) x :=
  cutoffReadoutH1_base D V hV ψ hψ I z

theorem cutoffReadoutH10_norm_le
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : E) :
    ‖cutoffReadoutH10 D V hV ψ hψ e he I hi z‖ ≤
      ‖cutoffReadoutH1 D V hV ψ hψ I‖ * ‖z‖ :=
  (cutoffReadoutH1 D V hV ψ hψ I).le_opNorm z

end WeightedCalderon.SuperquadraticSource
end
