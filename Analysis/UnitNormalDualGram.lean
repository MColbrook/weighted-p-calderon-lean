module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! The unit normal block of the TRUE inverse-chart Gram matrix gives the
normal/tangent block of the forward-adjoint chart gradient. Both inverse
identities are genuine hypotheses of this linear algebra theorem, later derived
from the actual local diffeomorphism. No fixed-centre-to-whole-face inference.
Codex AI; Mathlib adjoint and finite basis reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem actual_adjoint_normal_eq_inverse_unit_normal
    {n : ℕ} (H F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (k : Fin n) (hFH : ∀ x,F (H x) = x) (hHF : ∀ x,H (F x) = x)
    (hBlock : ∀ j,⟪H (EuclideanSpace.single k 1),H (EuclideanSpace.single j 1)⟫_ℝ =
      if k=j then 1 else 0) :
    F.adjoint (EuclideanSpace.single k 1) = H (EuclideanSpace.single k 1) := by
  have hNormal (x : EuclideanSpace ℝ (Fin n)) :
      ⟪H (EuclideanSpace.single k 1),H x⟫_ℝ = x k := by
    have he : x = ∑ j : Fin n,x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    calc
      _ = ⟪H (EuclideanSpace.single k 1),
          H (∑ j : Fin n,x j • EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by rw [←he]
      _ = ∑ j : Fin n,x j*⟪H (EuclideanSpace.single k 1),H (EuclideanSpace.single j 1)⟫_ℝ := by
        simp only [map_sum,map_smul,inner_sum,inner_smul_right,smul_eq_mul]
      _ = x k := by simp only [hBlock,mul_ite,mul_one,mul_zero]; simp
  apply ext_inner_right ℝ
  intro y
  calc
    _ = ⟪EuclideanSpace.single k 1,F y⟫_ℝ := F.adjoint_inner_left y _
    _ = F y k := by simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    _ = ⟪H (EuclideanSpace.single k 1),H (F y)⟫_ℝ := (hNormal (F y)).symm
    _ = _ := by rw [hHF]

theorem actual_forward_adjoint_mixed_normal_orthogonal
    {n : ℕ} (H F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (k : Fin n) (hFH : ∀ x,F (H x) = x) (hHF : ∀ x,H (F x) = x)
    (hBlock : ∀ j,⟪H (EuclideanSpace.single k 1),H (EuclideanSpace.single j 1)⟫_ℝ =
      if k=j then 1 else 0) :
    ∀ i : Fin n,i ≠ k →
      ⟪F.adjoint (EuclideanSpace.single i 1),F.adjoint (EuclideanSpace.single k 1)⟫_ℝ = 0 := by
  intro i hik
  rw [actual_adjoint_normal_eq_inverse_unit_normal H F k hFH hHF hBlock,
    F.adjoint_inner_left,hFH]
  simp [EuclideanSpace.inner_single_left,Pi.single_apply,hik,hik.symm]

end WeightedCalderon.CriticalRegularity
