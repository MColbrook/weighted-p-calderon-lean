module
public import ExteriorCommonCoerciveForm
public import ExteriorFullSource

/-! The full exterior/interior variational source with the SAME literal
common coercive exterior form B. All pair tests and the actual complete
interior correction subspace are retained. Coercivity is DERIVED for the
product norm from B's proved coercivity and the actual lift norm.
Codex AI, adapting Root's accepted full-pair
projection source and norm bounds; pinned Mathlib/PDEAtlas solve and
weak uniqueness are reused. Physical forms are supplied by the genuine
matrix realization, rather than replacing B by a reference inner product. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (B : X →L[ℝ] X →L[ℝ] ℝ)
variable (M : Submodule ℝ Y) (L : X →L[ℝ] Y)

def coerciveExtendedForm : (X × M) →L[ℝ] (X × M) →L[ℝ] ℝ :=
  let P : (X × M) →L[ℝ] (X × M) →L[ℝ] ℝ :=
    B.bilinearComp (ContinuousLinearMap.fst ℝ X M) (ContinuousLinearMap.fst ℝ X M)
  let Q : (X × M) →L[ℝ] (X × M) →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (pairInteriorLift M L) (pairInteriorLift M L)
  P + Q

theorem coerciveExtendedForm_apply (x w : X) (m k : M) :
    coerciveExtendedForm B M L (x,m) (w,k) =
      B x w + ⟪L x+(m:Y),L w+(k:Y)⟫_ℝ := rfl

theorem coerciveExtendedForm_symmetric
    (hB : ∀ x w : X,B x w=B w x) (state test : X × M) :
    coerciveExtendedForm B M L state test=coerciveExtendedForm B M L test state := by
  rcases state with ⟨x,m⟩
  rcases test with ⟨w,k⟩
  simp only [coerciveExtendedForm_apply,hB x w,real_inner_comm]

theorem coerciveExtendedForm_coercive (hB : IsCoercive B) :
    IsCoercive (coerciveExtendedForm B M L) := by
  obtain ⟨β,hβ,hB⟩ := hB
  let c : ℝ := min β 1
  let K : ℝ := 3+2*‖L‖^2
  have hc : 0<c := lt_min hβ (by norm_num)
  have hK : 0<K := extended_energy_product_bound_constant_pos L
  refine ⟨c/K,div_pos hc hK,?_⟩
  rintro ⟨x,m⟩
  have hprod : ‖(x,m)‖^2 ≤ ‖x‖^2+‖m‖^2 := by
    change (max ‖x‖ ‖m‖)^2 ≤ _
    rcases le_total ‖x‖ ‖m‖ with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg ‖x‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg ‖m‖]
  have hn : ‖(x,m)‖^2 ≤ K*(‖x‖^2+‖L x+(m:Y)‖^2) :=
    hprod.trans (extended_energy_lower_product_bound M L x m)
  have hcx : c*‖x‖^2 ≤ B x x := by
    calc
      _ ≤ β*‖x‖^2 := mul_le_mul_of_nonneg_right (min_le_left β 1) (sq_nonneg _)
      _ = β*‖x‖*‖x‖ := by ring
      _ ≤ _ := hB x
  have henergy : c*(‖x‖^2+‖L x+(m:Y)‖^2) ≤ B x x+‖L x+(m:Y)‖^2 := by
    have hy := mul_le_mul_of_nonneg_right (min_le_right β 1) (sq_nonneg ‖L x+(m:Y)‖)
    dsimp only [c] at *
    nlinarith
  calc
    (c/K)*‖(x,m)‖*‖(x,m)‖ = (c/K)*‖(x,m)‖^2 := by ring
    _ ≤ (c/K)*(K*(‖x‖^2+‖L x+(m:Y)‖^2)) :=
      mul_le_mul_of_nonneg_left hn (div_nonneg hc.le hK.le)
    _ = c*(‖x‖^2+‖L x+(m:Y)‖^2) := by field_simp [hK.ne']
    _ ≤ B x x+‖L x+(m:Y)‖^2 := henergy
    _ = coerciveExtendedForm B M L (x,m) (x,m) := by
      rw [coerciveExtendedForm_apply,real_inner_self_eq_norm_sq]

variable [CompleteSpace X] [CompleteSpace M]

def coerciveExtendedSource (hB : IsCoercive B) : StrongDual ℝ X →L[ℝ] (X × M) :=
  (coerciveReducedSource B M L hB).prod
    (-((M.orthogonalProjectionOnto.comp L).comp (coerciveReducedSource B M L hB)))

theorem coerciveExtendedSource_apply (hB : IsCoercive B) (ell : StrongDual ℝ X) :
    coerciveExtendedSource B M L hB ell =
      (coerciveReducedSource B M L hB ell,
        minimizingInteriorState M L (coerciveReducedSource B M L hB ell)) := rfl

theorem coerciveExtendedSource_equation
    (hB : IsCoercive B) (ell : StrongDual ℝ X) (test : X × M) :
    coerciveExtendedForm B M L (coerciveExtendedSource B M L hB ell) test = ell test.1 := by
  rcases test with ⟨w,k⟩
  rw [coerciveExtendedSource_apply,coerciveExtendedForm_apply,minimizingInteriorState_residual]
  have hd : L w+(k:Y) = residualLift M L w+(M.starProjection (L w)+(k:Y)) := by
    rw [residualLift_apply]
    abel
  have ho := M.starProjection_inner_eq_zero
    (L (coerciveReducedSource B M L hB ell))
    (M.starProjection (L w)+(k:Y))
    (M.add_mem (M.starProjection_apply_mem (L w)) k.property)
  rw [hd,inner_add_right]
  have ho' : ⟪residualLift M L (coerciveReducedSource B M L hB ell),
      M.starProjection (L w)+(k:Y)⟫_ℝ = 0 := ho
  rw [ho',add_zero]
  exact coerciveReducedSource_equation B M L hB ell w

theorem coerciveExtendedSource_unique
    (hB : IsCoercive B) (ell : StrongDual ℝ X) (state : X × M)
    (hs : ∀ test : X × M,coerciveExtendedForm B M L state test=ell test.1) :
    state=coerciveExtendedSource B M L hB ell :=
  PDE.Analysis.Variational.IsWeakSolution.unique
    (coerciveExtendedForm B M L) (coerciveExtendedForm_coercive B M L hB)
    (ell.comp (ContinuousLinearMap.fst ℝ X M)) hs
    (coerciveExtendedSource_equation B M L hB ell)

theorem coerciveExtendedSource_exterior_readout (hB : IsCoercive B) :
    (ContinuousLinearMap.fst ℝ X M).comp (coerciveExtendedSource B M L hB) =
      coerciveReducedSource B M L hB := by
  ext ell
  rfl

end WeightedCalderon.ExteriorHilbert
