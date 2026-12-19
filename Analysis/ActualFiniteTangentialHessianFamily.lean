module
public import ActualFiniteTangentialScalarFamily
public import ActualNormalHessianAlgebraHolder
import Mathlib.Tactic
/-! Finite tangential Hessian readings retain ONE unchanged Holder exponent.
A genuine positive common room and a finite common bound are constructed,
including the empty tangential family in dimension one. Codex AI; attributed
finite-positive-budget and actual halfball-closure geometry are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_finite_tangential_hessian_holder_family
    (P : E) {R : ℝ} (hR : 0<R) (γ : ℝ≥0)
    (U : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hLocal : ∀ t : {i : Fin (m+1) // i≠Fin.last m},
      ∃ (r : ℝ) (C : ℝ≥0) (H : Fin (m+1)→E→ℝ),
        0<r ∧
        (∀ j,HolderOnWith C γ (H j) (closure (HalfSpace.upper (m+1)∩ball P r))) ∧
        ∀ j,H j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM t.val U)) :
    ∃ (r : ℝ) (C : ℝ≥0)
      (H : {i : Fin (m+1) // i≠Fin.last m}→Fin (m+1)→E→ℝ),
      0<r ∧ r≤R/8 ∧
      (∀ i j,HolderOnWith C γ (H i j) (nativeClosedUpperBall P r)) ∧
      ∀ i j,H i j =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (partialDerivCLM i.val U) := by
  classical
  let I := {i : Fin (m+1) // i≠Fin.last m}
  choose rad cost H hRad hHolder hAE using hLocal
  let budget : Option I→ℝ≥0 := fun i => match i with
    | none => Real.toNNReal (R/8)
    | some t => Real.toNNReal (rad t/2)
  have hBudget (i : Option I) : 0<budget i := by
    cases i with
    | none => exact Real.toNNReal_pos.mpr (by positivity)
    | some t => exact Real.toNNReal_pos.mpr (div_pos (hRad t) (by norm_num))
  obtain ⟨ρ,hρ,_hρ1,hρB⟩ :=
    exists_actual_positive_finite_common_holder_exponent budget hBudget
  let r : ℝ := ρ
  have hr : 0<r := hρ
  have hrR : r≤R/8 := by
    have hb : (ρ : ℝ)≤(budget none : ℝ) := by exact_mod_cast hρB none
    simpa only [budget,Real.coe_toNNReal (R/8) (by positivity)] using hb
  have hrRad (t : I) : r≤rad t/2 := by
    have hb : (ρ : ℝ)≤(budget (some t) : ℝ) := by exact_mod_cast hρB (some t)
    simpa only [budget,Real.coe_toNNReal (rad t/2) (div_nonneg (hRad t).le (by norm_num))] using hb
  let C : ℝ≥0 := ∑ t : I,cost t
  refine ⟨r,C,H,hr,hrR,?_,?_⟩
  · intro t j
    have hSub : nativeClosedUpperBall P r⊆
        closure (HalfSpace.upper (m+1)∩ball P (rad t)) := by
      intro x hx
      have hxB : x∈ball P (rad t) := by
        have hxD : dist x P<r := hx.2
        have hb := hrRad t
        have hp := hRad t
        change dist x P<rad t
        linarith
      simpa only [inter_comm] using
        actual_open_ball_closed_upper_subset_halfball_closure P (rad t) ⟨hxB,hx.1⟩
    have hSmall := (hHolder t j).mono hSub
    have hCost : cost t≤C :=
      Finset.single_le_sum (fun t ht => (by positivity : (0 : ℝ≥0)≤cost t))
        (Finset.mem_univ t)
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hd : ‖H t j x-H t j y‖≤(cost t : ℝ)*dist x y^(γ : ℝ) := by
      simpa only [dist_eq_norm] using hSmall.dist_le hx hy
    exact hd.trans (mul_le_mul_of_nonneg_right
      (show (cost t : ℝ)≤(C : ℝ) by exact_mod_cast hCost)
      (Real.rpow_nonneg dist_nonneg _))
  · intro t j
    apply ae_restrict_of_ae_restrict_of_subset _ (hAE t j)
    intro x hx
    refine ⟨hx.1,?_⟩
    have hb := hrRad t
    have hp := hRad t
    have hxD : dist x P<r := hx.2
    change dist x P<rad t
    linarith
end WeightedCalderon.CriticalRegularity
