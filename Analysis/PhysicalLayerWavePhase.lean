module
public import PhysicalNormalChartBoundary
public import PhysicalChartExactAmplitude
public import PhysicalFiniteLayerTests

/-! The actual finite-layer phase is the literal Euclidean boundary-wave
phase, and every physical frontier point in the true normal-chart target
is on its actual zero-height face. These are calculus/geometry identities,
not a supplied wave trace, smooth extension or DN identification.
New Codex AI. The finite coordinate, inner-product,
frontier and prior attributed physical chart proofs retain authorship. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.BoundaryRapid
open CalderonPatch.BoundaryLayer
open scoped InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_tangential_phase_eq_inner (ξ : Fin m → ℝ) (h : ℝ) (y : Space m) :
    tangentialPhaseRead ξ h y=⟪y,(WithLp.toLp 2 ξ : Space m)⟫_ℝ / h := by
  simp [tangentialPhaseRead,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    div_eq_mul_inv,mul_comm]

theorem physical_tangential_wave_eq_boundary_wave (ξ : Fin m → ℝ) (h : ℝ)
    (a : Space m → ℂ) (y : Space m) :
    tangentialWave ξ h y*a y=complexBoundaryWave a (WithLp.toLp 2 ξ) h y := by
  simp only [tangentialWave,complexBoundaryWave,physical_tangential_phase_eq_inner,mul_comm]

theorem physical_signed_face_of_zero_height (z : Space (m+1)) (hz : z 0=0) :
    ∃ y : Space m,z=signedLayerCoordinates (y,(0 : ℝ)) := by
  let y : Space m := (signedLayerCoordinates.symm z).1
  have ht : (signedLayerCoordinates.symm z).2=0 := hz
  have hp : signedLayerCoordinates.symm z=(y,(0 : ℝ)) := Prod.ext rfl ht
  refine ⟨y,?_⟩
  calc
    z=signedLayerCoordinates (signedLayerCoordinates.symm z) :=
      (signedLayerCoordinates.apply_symm_apply z).symm
    _=signedLayerCoordinates (y,(0 : ℝ)) := congrArg signedLayerCoordinates hp

theorem physical_normal_chart_frontier_is_face
    (Ω : Set (Space (m+1))) (hΩ : IsOpen Ω)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hside : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    (x : Space (m+1)) (hx : x∈Ψ.target∩frontier Ω) :
    ∃ y : Space m,signedLayerCoordinates (y,(0 : ℝ))∈Ψ.source ∧
      Ψ (signedLayerCoordinates (y,(0 : ℝ)))=x := by
  have hz := physical_normal_chart_inverse_zero_on_frontier Ω hΩ Ψ 0 hside x hx
  obtain ⟨y,hy⟩ := physical_signed_face_of_zero_height (Ψ.symm x) hz
  refine ⟨y,?_,?_⟩
  · rw [← hy]
    exact Ψ.map_target hx.1
  · rw [← hy]
    exact Ψ.right_inv hx.1

end WeightedCalderon.GreenSource
