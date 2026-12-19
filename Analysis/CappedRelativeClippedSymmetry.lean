module
public import CappedNormalizedMatrix

/-! The ACTUAL relative clipped normalized constitutive matrix is symmetric,
including its positive diagonal replacement off the attained annulus.
True native classes inherit this exact identity through their literal AE rows.
No ellipticity, smoothness of the unknown or symmetry certificate is supplied.
Codex AI; actual normalized capped tensor symmetry and Mathlib Lp reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem actual_relative_clipped_capped_matrix_symmetric
    {n : ℕ} (p μ ε L θ α : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    cappedRelativeLevelMatrixEntry p μ ε L θ α g i j =
      cappedRelativeLevelMatrixEntry p μ ε L θ α g j i := by
  classical
  by_cases h : θ*μ ≤ ‖g‖ ∧ ‖g‖ ≤ μ
  · simp only [cappedRelativeLevelMatrixEntry,ite_eq_left h]
    exact normalized_capped_jacobian_symmetric p μ ε L hε hL g i j
  · simp only [cappedRelativeLevelMatrixEntry,ite_eq_right h]
    by_cases hij : i=j
    · simp only [hij,ite_eq_left rfl]
    · simp only [ite_eq_right hij,ite_eq_right (Ne.symm hij)]

theorem actual_native_relative_clipped_capped_matrix_symmetric
    {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (p μ ε L θ α : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Fin n → Fin n → DerivLp n ∞ V)
    (hD : ∀ i j,(D i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x =>
        γ x*cappedRelativeLevelMatrixEntry p μ ε L θ α (g x) i j) :
    AESymmetricCoefficient D := by
  intro i j
  filter_upwards [hD i j,hD j i] with x hx hy
  rw [hx,hy,actual_relative_clipped_capped_matrix_symmetric p μ ε L θ α hε hL (g x) i j]

end WeightedCalderon.CriticalRegularity
