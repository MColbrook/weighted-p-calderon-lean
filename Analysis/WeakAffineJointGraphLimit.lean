module
public import NativeWeakScalarLocalIdentification
public import NativeAffineWeakCompactness

/-! One genuine affine native Sobolev graph simultaneously identifies its
global actual weak-gradient limit and a local actual scalar limit. The SAME
weak ultrafilter is used for both coordinate identifications; no independently
chosen scalar or gradient graph is substituted. Codex AI; attributed existing
reflexive affine compactness and proved strong-L1/dual-separation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_affine_weak_graph_with_joint_scalar_gradient_limits
    {n : ℕ} {q : ENNReal} [Fact (1 ≤ q)]
    {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n Ω)] [IsFiniteMeasure (domainMeasure n S)]
    (hq : 1 < q) (hqtop : q ≠ ∞) (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (Q : WkpSpaceOn n 1 q Ω) (V : ℕ → WkpSpaceOn n 1 q Ω)
    (htrace : ∀ j,V j-Q ∈ wkp0SubmoduleOn)
    (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ j,‖V j‖ ≤ B)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hScalar : ∀ᵐ x ∂domainMeasure n S,
      Tendsto (fun j => wkpBaseCoordinateCLM (V j) x) atTop (𝓝 (g x)))
    (hGradient : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpGradientCLM (V j) x) atTop (𝓝 (a x))) :
    ∃ W : WkpSpaceOn n 1 q Ω,
      W-Q ∈ wkp0SubmoduleOn ∧
      (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n S] g ∧
      (wkpGradientCLM W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n Ω] a := by
  obtain ⟨W,F,hF,hWTrace,hWeak⟩ :=
    exists_native_affine_weak_ultrafilter_limit hq hqtop Q V htrace B hBound
  refine ⟨W,hWTrace,?_,?_⟩
  · exact native_weak_scalar_eq_ae_limit_on_subdomain hS hSΩ hq hqtop V W
      F hF hWeak B hB hBound g hScalar
  · exact native_weak_gradient_eq_ae_limit hq hqtop V W
      F hF hWeak B hB hBound a hGradient

end WeightedCalderon.CriticalRegularity
