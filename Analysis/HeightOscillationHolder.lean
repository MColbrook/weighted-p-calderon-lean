module
public import BoundaryInteriorHeightInterpolation
public import HolderDerivativeComposition

/-! Boundary range oscillation and the genuine normalized interior estimate
give pairwise Holder continuity. A raised height max(h,d/kappa) handles both
the near and far cases, retaining a single exponent and uniform constants.
This is a metric argument; the source composition proves both displayed
estimates from the actual PDE. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_holder_of_boundary_oscillation_and_actual_height_estimate
    {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1)
    (κ Cb Ci : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCb : 0 ≤ Cb) (hCi : 0 ≤ Ci) :
    ∃ (γ C : ℝ≥0),0 < γ ∧ γ < 1 ∧
      ∀ (g : X → F) (S : Set X) (height : X → ℝ),
      (∀ x ∈ S,0 < height x) →
      (∀ x ∈ S,∀ y ∈ S,dist x y ≤ 1) →
      (∀ x ∈ S,∀ y ∈ S,‖g x-g y‖ ≤ Cb*(height x+dist x y)^(b : ℝ)) →
      (∀ x ∈ S,∀ y ∈ S,dist x y ≤ κ*height x →
        ‖g x-g y‖ ≤ Ci*(dist x y/height x)^(a : ℝ)) →
      HolderOnWith C γ g S := by
  obtain ⟨γ,hγ,hγ1,hInterpolation⟩ :=
    exists_boundary_interior_height_interpolation_power a b ha hb ha1
  let A : ℝ := Cb*2^(b : ℝ)
  let Q : ℝ := Cb*(1+1/κ)^(b : ℝ)
  let B : ℝ := Ci+Q/κ^(a : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C : ℝ≥0 := Real.toNNReal (A+B)
  refine ⟨γ,C,hγ,hγ1,?_⟩
  intro g S height hHeight hDiam hBoundary hInterior
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  by_cases hxy : x = y
  · simp only [hxy,sub_self,norm_zero,dist_self]
    positivity
  let d : ℝ := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  have hd1 : d ≤ 1 := hDiam x hx y hy
  have hhx : 0 < height x := hHeight x hx
  let t : ℝ := max (height x) (d/κ)
  have ht : 0 < t := (hHeight x hx).trans_le (le_max_left _ _)
  have hht : height x ≤ t := le_max_left _ _
  have hdt : d ≤ κ*t := by
    have hh := (div_le_iff₀ hκ).mp (le_max_right (height x) (d/κ))
    simpa only [mul_comm] using hh
  have hdt' : d ≤ t := hdt.trans (mul_le_of_le_one_left ht.le hκ1)
  have hRaise : ‖g x-g y‖ ≤ A*t^(b : ℝ) := by
    have hh : height x+d ≤ 2*t := by linarith only [hht,hdt']
    calc
      _ ≤ Cb*(height x+d)^(b : ℝ) := hBoundary x hx y hy
      _ ≤ Cb*(2*t)^(b : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hh b.coe_nonneg) hCb
      _ = A*t^(b : ℝ) := by rw [Real.mul_rpow (by norm_num) ht.le]; dsimp only [A]; ring
  have hLocal : ‖g x-g y‖ ≤ B*(d/t)^(a : ℝ) := by
    by_cases hNear : d ≤ κ*height x
    · have hMax : t = height x := max_eq_left ((div_le_iff₀ hκ).mpr (by simpa only [mul_comm] using hNear))
      rw [hMax]
      exact (hInterior x hx y hy hNear).trans
        (mul_le_mul_of_nonneg_right (by
          dsimp only [B]
          exact le_add_of_nonneg_right (div_nonneg hQ (Real.rpow_nonneg hκ.le _)))
          (Real.rpow_nonneg (div_nonneg hd.le (hHeight x hx).le) _))
    · have hFar : height x ≤ d/κ := by
        apply (le_div_iff₀ hκ).mpr
        linarith only [lt_of_not_ge hNear]
      have hMax : t = d/κ := max_eq_right hFar
      have hRatio : d/t = κ := by rw [hMax]; field_simp [hd.ne',hκ.ne']
      have hBudget : height x+d ≤ (1+1/κ)*d := by
        have he : (1+1/κ)*d = d/κ+d := by ring
        rw [he]
        exact add_le_add hFar le_rfl
      have hQBound : ‖g x-g y‖ ≤ Q := by
        calc
          _ ≤ Cb*(height x+d)^(b : ℝ) := hBoundary x hx y hy
          _ ≤ Cb*((1+1/κ)*d)^(b : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hBudget b.coe_nonneg) hCb
          _ = Q*d^(b : ℝ) := by rw [Real.mul_rpow (by positivity) hd.le]; dsimp only [Q]; ring
          _ ≤ Q := mul_le_of_le_one_right hQ (Real.rpow_le_one hd.le hd1 b.coe_nonneg)
      rw [hRatio]
      apply hQBound.trans
      have hp : 0 < κ^(a : ℝ) := Real.rpow_pos_of_pos hκ _
      calc
        Q ≤ Ci*κ^(a : ℝ)+Q := le_add_of_nonneg_left (mul_nonneg hCi hp.le)
        _ = B*κ^(a : ℝ) := by dsimp only [B]; field_simp [hp.ne'] <;> ring
  have hFinal := hInterpolation A B d t ‖g x-g y‖ hA hB hd hd1 ht hRaise hLocal
  change ‖g x-g y‖ ≤ (Real.toNNReal (A+B) : ℝ)*d^(γ : ℝ)
  rw [Real.coe_toNNReal _ (add_nonneg hA hB)]
  exact hFinal

end WeightedCalderon.CriticalRegularity
