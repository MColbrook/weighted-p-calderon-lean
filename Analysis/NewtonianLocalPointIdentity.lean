module
public import NewtonianMatrixPointIdentity
public import SmoothSymmetricMatrixLocalization
import Mathlib.Tactic

/-! The actual Newtonian point law for a merely locally smooth symmetric
quadratic perturbation. A genuine global coefficient germ is constructed,
proved to retain the true Taylor bounds, and eliminated from the conclusion.
Codex AI; attributed compact-germ and native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem local_newtonian_quadratic_matrix_compact_point_identity
    (hn : 3≤n) (S : Set E) (hS : IsOpen S)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiffOn ℝ ∞ (a i j) S)
    (hs : ∀ i j x,x∈S → a i j x=a j i x)
    (R B : ℝ) (hR : 0<R) (hB : 0≤B) (hRoom : closedBall (0 : E) R⊆S)
    (hVal : ∀ x∈closedBall (0 : E) R,∀ i j,|a i j x|≤B*‖x‖^2)
    (hDer : ∀ x∈closedBall (0 : E) R,∀ k i j,|PDE.partialDeriv k (a i j) x|≤B*‖x‖)
    (phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ)) :
    (∫ x,fundamentalSolution n x*scalarMatrixNegativeDivergence
        (fun i j y => (if i=j then (1 : ℝ) else 0)+a i j y) phi x)=
      phi 0+∫ x,newtonianCoefficientResidual a x*phi x := by
  obtain ⟨b,hb,hbs,hbg⟩ := exists_global_smooth_symmetric_matrix_germ
    S (closedBall (0 : E) R) hS (isCompact_closedBall _ _) hRoom a ha hs
  have hValB (x : E) (hx : x∈ball (0 : E) R) (i j : Fin n) :
      |b i j x|≤B*‖x‖^2 := by
    rw [(hbg x (ball_subset_closedBall hx) i j).eq_of_nhds]
    exact hVal x (ball_subset_closedBall hx) i j
  have hDerB (x : E) (hx : x∈ball (0 : E) R) (k i j : Fin n) :
      |PDE.partialDeriv k (b i j) x|≤B*‖x‖ := by
    rw [PDE.partialDeriv_eq_of_fderiv_eq
      ((hbg x (ball_subset_closedBall hx) i j).fderiv_eq (𝕜 := ℝ)) k]
    exact hDer x (ball_subset_closedBall hx) k i j
  have hPoint := newtonian_quadratic_matrix_compact_point_identity
    hn b hb hbs R B hR hB hValB hDerB phi
  have hLeft : (∫ x,fundamentalSolution n x*scalarMatrixNegativeDivergence
        (fun i j y => (if i=j then (1 : ℝ) else 0)+b i j y) phi x)=
      ∫ x,fundamentalSolution n x*scalarMatrixNegativeDivergence
        (fun i j y => (if i=j then (1 : ℝ) else 0)+a i j y) phi x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hx : x∈tsupport (phi : E → ℝ)
      · apply congrArg (fun t : ℝ => fundamentalSolution n x*t)
        apply scalarMatrixNegativeDivergence_coeff_germ
        intro i j
        filter_upwards [hbg x (ball_subset_closedBall (phi.tsupport_subset hx)) i j] with y hy
        exact congrArg (fun t : ℝ => (if i=j then (1 : ℝ) else 0)+t) hy
      · rw [scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x hx,
          scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x hx]
  have hRight : (∫ x,newtonianCoefficientResidual b x*phi x)=
      ∫ x,newtonianCoefficientResidual a x*phi x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hx : x∈tsupport (phi : E → ℝ)
      · apply congrArg (fun t : ℝ => t*phi x)
        exact scalarMatrixNegativeDivergence_coeff_germ b a (fundamentalSolution n) x
          (hbg x (ball_subset_closedBall (phi.tsupport_subset hx)))
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  exact hLeft.symm.trans (hPoint.trans (congrArg (fun t : ℝ => phi 0+t) hRight))

end WeightedCalderon.DistributionRegularity
