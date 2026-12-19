module
public import NormalCovectorShear
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Genuine physical point shear paired with the constructed covector shear.
The point map preserves height and fixes the ENTIRE face. The displayed
duality identity uses the actual Riesz vector, not an assumed matrix relation.
Mathlib product/Riesz calculus (Apache-2.0) reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def normalPointShear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1 - p.2 • v, p.2)
  invFun p := (p.1 + p.2 • v, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_smul, sub_add_sub_comm]
  map_smul' c p := by ext <;> simp [smul_sub, smul_smul, smul_eq_mul]
  continuous_toFun := (continuous_fst.sub
    (continuous_snd.smul continuous_const)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add
    (continuous_snd.smul continuous_const)).prodMk continuous_snd

theorem normalPointShear_preserves_height
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (p : E × ℝ) :
    (normalPointShear v p).2 = p.2 := rfl

theorem normalPointShear_fixes_face
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v x : E) :
    normalPointShear v (x,0) = (x,0) := by
  simp [normalPointShear]

theorem normalPointShear_covector_duality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ell : E →L[ℝ] ℝ) (x y : E) (t s : ℝ) :
    ⟪(normalPointShear ((InnerProductSpace.toDual ℝ E).symm ell) (x,t)).1,y⟫_ℝ +
      (normalPointShear ((InnerProductSpace.toDual ℝ E).symm ell) (x,t)).2 * s =
    ⟪x,(normalCovectorShear ell (y,s)).1⟫_ℝ +
      t * (normalCovectorShear ell (y,s)).2 := by
  change ⟪x-t • ((InnerProductSpace.toDual ℝ E).symm ell),y⟫_ℝ + t*s =
    ⟪x,y⟫_ℝ + t*(s-ell y)
  rw [inner_sub_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  ring

end WeightedCalderon.CriticalRegularity
