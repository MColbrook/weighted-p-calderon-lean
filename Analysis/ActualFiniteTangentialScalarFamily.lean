module
public import ActualClosedTangentScalarReading
/-! A finite family of genuine local tangential scalar C1/Holder readings yields
ONE common positive halfball, exponent and actual gradient Holder budget.
The finite radius and exponent are constructed, and AE derivative readings are
identified at EVERY point of the closed halfball by actual continuity.
No common modulus, radius, or closed-face tangent reading is a premise.
Attributed project finite-positive-exponent, Riesz, and true AE/closure proofs
are reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric SobolevSpace
open scoped NNReal ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_common_tangential_scalar_C1_holder_family
    (P : X) (R0 : ℝ) (hR0 : 0 < R0) (β : ℝ≥0) (hβ : 0 < β)
    (w : X → ℝ) (hw : ContDiff ℝ 1 w)
    (hLocal : ∀ k : Fin (m+1),k ≠ Fin.last m →
      ∃ (r : ℝ) (a C : ℝ≥0) (θ : X → ℝ),
        0 < r ∧ 0 < a ∧ a < 1 ∧ ContDiff ℝ 1 θ ∧
        HolderWith C a (fderiv ℝ θ) ∧
        θ =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P r)]
          PDE.partialDeriv k w) :
    ∃ (r : ℝ) (a C : ℝ≥0) (θ : Fin (m+1) → X → ℝ),
      0 < r ∧ r ≤ R0/8 ∧ r ≤ 1/8 ∧ 0 < a ∧ a < 1 ∧ a ≤ β ∧
      (∀ k,k ≠ Fin.last m → ContDiff ℝ 1 (θ k)) ∧
      (∀ k,k ≠ Fin.last m → HolderOnWith C a (gradient (θ k))
        (closedBall P (2*r)∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ k,k ≠ Fin.last m → EqOn (θ k) (fun x => gradient w x k)
        (closedBall P (2*r)∩{x | 0 ≤ x (Fin.last m)}) := by
  classical
  let I := {k : Fin (m+1) // k ≠ Fin.last m}
  have hStates (i : I) := hLocal i.val i.property
  choose rad α cost tangent hRad hα hα1 hSmooth hHolder hAE using hStates
  let radBudget : Option I → ℝ≥0 := fun i => match i with
    | none => Real.toNNReal (min (R0/8) (1/8))
    | some j => Real.toNNReal (rad j/4)
  have hRadBudget : ∀ i,0 < radBudget i := by
    intro i
    cases i with
    | none =>
      change 0 < Real.toNNReal (min (R0/8) (1/8))
      exact Real.toNNReal_pos.mpr (lt_min (by positivity) (by norm_num))
    | some j =>
      change 0 < Real.toNNReal (rad j/4)
      exact Real.toNNReal_pos.mpr (div_pos (hRad j) (by norm_num))
  obtain ⟨ρ,hρ,_,hρBudget⟩ :=
    exists_actual_positive_finite_common_holder_exponent radBudget hRadBudget
  let r : ℝ := ρ
  have hr : 0 < r := hρ
  have hrSmall : r ≤ min (R0/8) (1/8) := by
    have h : (ρ : ℝ) ≤ (radBudget none : ℝ) := by exact_mod_cast hρBudget none
    simpa only [radBudget,Real.coe_toNNReal (min (R0/8) (1/8)) (by positivity : 0 ≤ min (R0/8) (1/8))] using h
  have hr0 : r ≤ R0/8 := hrSmall.trans (min_le_left _ _)
  have hr1 : r ≤ 1/8 := hrSmall.trans (min_le_right _ _)
  have hrRad (i : I) : r ≤ rad i/4 := by
    have h : (ρ : ℝ) ≤ (radBudget (some i) : ℝ) := by exact_mod_cast hρBudget (some i)
    simpa only [radBudget,Real.coe_toNNReal (rad i/4) (div_nonneg (hRad i).le (by norm_num))] using h
  let exponent : Option I → ℝ≥0 := fun i => match i with
    | none => β
    | some j => α j
  have hExponent : ∀ i,0 < exponent i := by
    intro i
    cases i with
    | none => exact hβ
    | some j => exact hα j
  obtain ⟨a,ha,ha1,haEach⟩ :=
    exists_actual_positive_finite_common_holder_exponent exponent hExponent
  have haβ : a ≤ β := haEach none
  have haα (i : I) : a ≤ α i := haEach (some i)
  let C : ℝ≥0 := ∑ i : I,cost i
  let θ : Fin (m+1) → X → ℝ := fun k =>
    if hk : k ≠ Fin.last m then tangent ⟨k,hk⟩ else 0
  let K := closedBall P (2*r)∩{x : X | 0 ≤ x (Fin.last m)}
  have hDiameter : ∀ x ∈ K,∀ y ∈ K,dist x y ≤ 1 := by
    intro x hx y hy
    have hxD : dist x P ≤ 2*r := hx.1
    have hyD : dist y P ≤ 2*r := hy.1
    have ht := dist_triangle_right x y P
    linarith only [ht,hxD,hyD,hr1]
  refine ⟨r,a,C,θ,hr,hr0,hr1,ha,ha1,haβ,?_,?_,?_⟩
  · intro k hk
    simpa only [θ,dif_pos hk] using hSmooth (⟨k,hk⟩ : I)
  · intro k hk
    let i : I := ⟨k,hk⟩
    have hH := (actual_gradient_holder_of_actual_fderiv_holder
      (tangent i) (cost i) (α i) (hHolder i)).holderOnWith K
    have hLow := actual_holderOn_decrease_exponent_of_diameter_le_one K
      (gradient (tangent i)) (cost i) a (α i) (haα i) hDiameter hH
    have hCost : cost i ≤ C :=
      Finset.single_le_sum (fun j hj => (by positivity : (0 : ℝ≥0) ≤ cost j))
        (Finset.mem_univ i)
    have hCostR : (cost i : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCost
    have hResult : HolderOnWith C a (gradient (tangent i)) K := by
      apply actual_holderOnWith_of_norm_distance_bound
      intro x hx y hy
      have hxy : ‖gradient (tangent i) x-gradient (tangent i) y‖ ≤
          (cost i : ℝ)*dist x y^(a : ℝ) := by
        simpa only [dist_eq_norm] using hLow.dist_le hx hy
      exact hxy.trans (mul_le_mul_of_nonneg_right hCostR (Real.rpow_nonneg dist_nonneg _))
    simpa only [θ,dif_pos hk] using hResult
  · intro k hk
    let i : I := ⟨k,hk⟩
    have hSmall : 2*r < rad i := by
      have hb := hrRad i
      have hp := hRad i
      linarith only [hb,hp]
    have hEq := actual_tangent_scalar_eq_on_closed_halfball_of_ae P
      (hRad i) hSmall w (tangent i) hw (hSmooth i).continuous k (hAE i)
    simpa only [θ,dif_pos hk] using hEq

end WeightedCalderon.CriticalRegularity
