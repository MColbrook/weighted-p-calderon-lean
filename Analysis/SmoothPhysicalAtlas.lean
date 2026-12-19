module
public import GeometricBoundary
public import SmoothChartBoundaryJacobian
public import SupportedFiniteRegularity

/-! Smooth physical atlases and actual localized surface densities.
The atlas is constructed from the source defining-function boundary. Its
globally smooth chart representatives are retained, and the surface density
is the genuine normDet Jacobian from the pinned PDEAtlas area formula.
The density smoothness and support gluing reuse the attributed earlier
project proofs; no density certificate is assumed.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_smooth_physical_boundary_atlas {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) :
    ∃ A : Boundary.C1ExtensionAtlas (m+1)
        (D.carrier : Set (Space (m+1))),
      (∀ i, ContDiff ℝ ∞ (A.chart i)) ∧
      (∀ i, ContDiff ℝ ∞ (A.chart i).symm) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  exact D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded

variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem smooth_chartBoundaryParametrization (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (A.chart i).symm) :
    ContDiff ℝ ∞ (chartBoundaryParametrization (m := m) (Ω := Ω) i) :=
  hs.comp (flatEmbeddingContinuousLinearMap (n := m)).contDiff

theorem smooth_compact_localized_chartBoundaryJacobian (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (A.chart i).symm)
    (ρ : Space m → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρU : tsupport ρ ⊆ chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :
    ContDiff ℝ ∞ (fun x => ρ x * chartBoundaryJacobian (m := m) (Ω := Ω) i x) ∧
      HasCompactSupport (fun x => ρ x * chartBoundaryJacobian (m := m) (Ω := Ω) i x) ∧
      tsupport (fun x => ρ x * chartBoundaryJacobian (m := m) (Ω := Ω) i x) ⊆
        tsupport ρ := by
  have h := CriticalRegularity.supported_contDiff_scalar_product
    (⊤ : ℕ∞) (chartBoundaryParameterDomain (m := m) (Ω := Ω) i)
    (isOpen_chartBoundaryParameterDomain i) ρ
    (chartBoundaryJacobian (m := m) (Ω := Ω) i) hρ hρc hρU
    (smoothOn_chartBoundaryJacobian i hs)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end WeightedCalderon.GreenSource
