module
public import BoundarySizeGeometry
/-! Genuine common C2 budgets for the actual affine smooth datum family.
This is preparatory math for D020, not the unknown-solution gradient estimate.
Codex AI. Mathlib differential linearity,
Riesz gradient and compact boundedness are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem actual_gradient_affine_smooth_datum
    (f h : E→ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    gradient (f+t•h) = fun x => gradient f x+t•gradient h x := by
  funext x
  have hfd := hf.differentiable (by simp) x
  have hhd := hh.differentiable (by simp) x
  simp only [gradient,fderiv_add hfd (hhd.const_smul t),fderiv_const_smul hhd t,
    map_add,map_smul]

theorem actual_gradient_derivative_affine_smooth_datum
    (f h : E→ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (t : ℝ) (x : E) :
    fderiv ℝ (gradient (f+t•h)) x =
      fderiv ℝ (gradient f) x+t•fderiv ℝ (gradient h) x := by
  rw [actual_gradient_affine_smooth_datum f h hf hh t]
  have hgf := gradient_contDiff_one_of_two f (hf.of_le (by simp))
  have hgh := gradient_contDiff_one_of_two h (hh.of_le (by simp))
  have hfd := hgf.differentiable (by norm_num) x
  have hhd := hgh.differentiable (by norm_num) x
  change fderiv ℝ (gradient f+t•gradient h) x = _
  rw [fderiv_add hfd (hhd.const_smul t),fderiv_const_smul hhd t]

theorem exists_actual_uniform_affine_smooth_datum_C2_budget
    (K : Set E) (hK : IsCompact K) (f h : E→ℝ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ∃ B : ℝ,1 ≤ B ∧ ∀ t : ℝ,|t| ≤ 1 → ∀ x∈K,
      |(f+t•h) x| ≤ B ∧ ‖gradient (f+t•h) x‖ ≤ B ∧
        ‖fderiv ℝ (gradient (f+t•h)) x‖ ≤ B := by
  have hgf := gradient_contDiff_one_of_two f (hf.of_le (by simp))
  have hgh := gradient_contDiff_one_of_two h (hh.of_le (by simp))
  obtain ⟨A0,hA0⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B0,hB0⟩ := hK.exists_bound_of_continuousOn hh.continuous.continuousOn
  obtain ⟨A1,hA1⟩ := hK.exists_bound_of_continuousOn hgf.continuous.continuousOn
  obtain ⟨B1,hB1⟩ := hK.exists_bound_of_continuousOn hgh.continuous.continuousOn
  obtain ⟨A2,hA2⟩ := hK.exists_bound_of_continuousOn (hgf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B2,hB2⟩ := hK.exists_bound_of_continuousOn (hgh.continuous_fderiv (by norm_num)).continuousOn
  let B := 1+|A0|+|B0|+|A1|+|B1|+|A2|+|B2|
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [abs_nonneg A0,abs_nonneg B0,abs_nonneg A1,abs_nonneg B1,abs_nonneg A2,abs_nonneg B2]
  refine ⟨B,hB,?_⟩
  intro t ht x hx
  have hsmul {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (v : Y) : ‖t•v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg v)
  have h0 : ‖(f+t•h) x‖ ≤ A0+B0 := by
    change ‖f x+t•h x‖ ≤ A0+B0
    exact (norm_add_le _ _).trans (add_le_add (hA0 x hx) ((hsmul (h x)).trans (hB0 x hx)))
  have h1 : ‖gradient (f+t•h) x‖ ≤ A1+B1 := by
    rw [actual_gradient_affine_smooth_datum f h hf hh t]
    exact (norm_add_le _ _).trans (add_le_add (hA1 x hx) ((hsmul (gradient h x)).trans (hB1 x hx)))
  have h2 : ‖fderiv ℝ (gradient (f+t•h)) x‖ ≤ A2+B2 := by
    rw [actual_gradient_derivative_affine_smooth_datum f h hf hh t x]
    exact (norm_add_le _ _).trans (add_le_add (hA2 x hx) ((hsmul (fderiv ℝ (gradient h) x)).trans (hB2 x hx)))
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_eq_abs] at h0
    exact h0.trans (by dsimp [B]; linarith [le_abs_self A0,le_abs_self B0,abs_nonneg A1,abs_nonneg B1,abs_nonneg A2,abs_nonneg B2])
  · exact h1.trans (by dsimp [B]; linarith [le_abs_self A1,le_abs_self B1,abs_nonneg A0,abs_nonneg B0,abs_nonneg A2,abs_nonneg B2])
  · exact h2.trans (by dsimp [B]; linarith [le_abs_self A2,le_abs_self B2,abs_nonneg A0,abs_nonneg B0,abs_nonneg A1,abs_nonneg B1])

end WeightedCalderon.CriticalRegularity
end
