module
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-! Actual frozen bilinear-form shear removing the mixed normal block.
The continuous linear equivalence and the eliminating functional are CONSTRUCTED
from the true positive symmetric bilinear form. Cross cancellation is at the
fixed freezing point, not along the whole boundary. The pulled-back form remains
positive. Reuse: Mathlib product operators/bilinear calculus, Apache-2.0.
New proof: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def normalCovectorShear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1, p.2 - ell p.1)
  invFun p := (p.1, p.2 + ell p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [map_add, sub_add_sub_comm]
  map_smul' c p := by ext <;> simp [map_smul, smul_eq_mul, mul_sub]
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (ell.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (ell.continuous.comp continuous_fst))

theorem normalCovectorShear_fixes_normal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →L[ℝ] ℝ) (t : ℝ) :
    normalCovectorShear ell (0,t) = (0,t) := by
  simp [normalCovectorShear]

theorem exists_actual_positive_normal_block_shear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
    (hSym : ∀ v w, B v w = B w v)
    (hPos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ ell : E →L[ℝ] ℝ,
      (∀ x : E,
        B (normalCovectorShear ell (x,0)) (normalCovectorShear ell (0,1)) = 0 ∧
        B (normalCovectorShear ell (0,1)) (normalCovectorShear ell (x,0)) = 0) ∧
      ∀ v : E × ℝ, v ≠ 0 →
        0 < B (normalCovectorShear ell v) (normalCovectorShear ell v) := by
  let a : ℝ := B (0,1) (0,1)
  have ha : 0 < a := hPos (0,1) (by simp)
  let row : E →L[ℝ] ℝ :=
    (B.flip (0,1)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let ell : E →L[ℝ] ℝ := a⁻¹ • row
  have hNormal : normalCovectorShear ell (0,1) = (0,1) :=
    normalCovectorShear_fixes_normal ell 1
  have hCross (x : E) :
      B (normalCovectorShear ell (x,0)) (normalCovectorShear ell (0,1)) = 0 := by
    rw [hNormal]
    change B (x,(0 : ℝ)-ell x) (0,1) = 0
    rw [zero_sub]
    have hx : (x,-ell x) = (x,0) + (-ell x) • ((0,1) : E × ℝ) := by
      ext <;> simp
    rw [hx]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    change row x + (-(a⁻¹ * row x)) * a = 0
    field_simp [ha.ne']
    <;> ring
  refine ⟨ell, ?_, ?_⟩
  · intro x
    exact ⟨hCross x, (hSym _ _).trans (hCross x)⟩
  · intro v hv
    apply hPos
    intro hZero
    apply hv
    apply (normalCovectorShear ell).injective
    simpa only [map_zero] using hZero

end WeightedCalderon.CriticalRegularity
