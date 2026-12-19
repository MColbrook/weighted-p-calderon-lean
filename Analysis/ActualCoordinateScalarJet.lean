module
public import NativeContinuousGradientClassicalScalar
public import ClosedHalfspaceScalarJet
public import PDE.Analysis.Normed.PiLp.CompareExp
import Mathlib.Tactic

/-! Finite ACTUAL gradient coordinates give a Holder Frechet jet by the real
Riesz isometry. The SAME continuous scalar and its actual interior Frechet
derivative then give the true relative derivative on the closed halfspace.
No arbitrary vector extension is treated as a scalar jet. Mathlib Riesz
isometry and the reviewed convex-open derivative-limit proof are reused with
attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace
open scoped NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_coordinate_holder_inner_gradient_field
    {n : ℕ} (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (C a : ℝ≥0)
    (hG : ∀ i,HolderOnWith C a (G i) S) :
    HolderOnWith ((n : ℝ≥0)*C) a
      (fun x => innerSL ℝ (WithLp.toLp 2 (fun i => G i x))) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [←map_sub,innerSL_apply_norm]
  calc
    _ ≤ ∑ i : Fin n,‖(WithLp.toLp 2 (fun i => G i x)-
        WithLp.toLp 2 (fun i => G i y) : EuclideanSpace ℝ (Fin n)) i‖ :=
      PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin n,(C : ℝ)*dist x y^(a : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖G i x-G i y‖ ≤ (C : ℝ)*dist x y^(a : ℝ)
      simpa only [dist_eq_norm] using (hG i).dist_le hx hy
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        NNReal.coe_mul,NNReal.coe_natCast]
      ring

theorem actual_closed_scalar_jet_of_actual_continuous_gradient
    {m : ℕ} (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hv : Continuous v) (hG : ∀ i,Continuous (G i))
    (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ) (C a : ℝ≥0)
    (hHolder : ∀ i,HolderOnWith C a (G i)
      (closure (HalfSpace.upper (m+1) ∩ ball P R)))
    (hDeriv : ∀ x ∈ HalfSpace.upper (m+1) ∩ ball P R,
      HasFDerivAt v (innerSL ℝ (WithLp.toLp 2 (fun i => G i x))) x) :
    HolderOnWith (((m+1 : ℕ) : ℝ≥0)*C) a
      (fun x => innerSL ℝ (WithLp.toLp 2 (fun i => G i x)))
      (ball P R ∩ {x | 0 ≤ x (Fin.last m)}) ∧
    ∀ x ∈ ball P R ∩ {x | 0 ≤ x (Fin.last m)},
      HasFDerivWithinAt v (innerSL ℝ (WithLp.toLp 2 (fun i => G i x)))
        {y | 0 ≤ y (Fin.last m)} x := by
  let D := fun x : EuclideanSpace ℝ (Fin (m+1)) =>
    innerSL ℝ (WithLp.toLp 2 (fun i => G i x))
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hIncluded : ball P R ∩ {x | 0 ≤ x (Fin.last m)} ⊆
      closure (HalfSpace.upper (m+1) ∩ ball P R) := by
    intro x hx
    simpa only [inter_comm] using actual_open_ball_closed_upper_subset_halfball_closure P R hx
  refine ⟨(actual_coordinate_holder_inner_gradient_field G _ C a hHolder).mono hIncluded,?_⟩
  apply actual_closed_halfspace_derivative_of_continuous_interior_jet v D P R
  · intro x hx
    exact (hDeriv x ⟨hx.2,hx.1⟩).differentiableAt.differentiableWithinAt
  · exact hv.continuousOn
  · exact hD.continuousOn
  · intro x hx
    exact (hDeriv x ⟨hx.2,hx.1⟩).fderiv

end WeightedCalderon.CriticalRegularity
