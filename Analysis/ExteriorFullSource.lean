module
public import ExteriorFunctionalReduction
public import ExteriorEnergyNormBounds
/-! Constructed bounded full-pair source and its equation against every pair.
The actual form is coercive for the complete product Banach topology; all
interior/exterior tests are retained. Physical collar, trace, gluing and Green
kernel realization are separate. Reuse: Mathlib continuous linear maps,
Hilbert projection and PDEAtlas coercive weak uniqueness (Apache-2.0).
New assembly: Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (M : Submodule ℝ Y) (L : X →L[ℝ] Y)

def pairInteriorLift : X × M →L[ℝ] Y :=
  L.comp (ContinuousLinearMap.fst ℝ X M) +
    M.subtypeL.comp (ContinuousLinearMap.snd ℝ X M)

def extendedForm : (X × M) →L[ℝ] (X × M) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ X M)
    (ContinuousLinearMap.fst ℝ X M) +
    (innerSL ℝ).bilinearComp (pairInteriorLift M L) (pairInteriorLift M L)

@[simp] theorem extendedForm_apply (x w : X) (m k : M) :
    extendedForm M L (x,m) (w,k) =
      ⟪x,w⟫_ℝ + ⟪L x+(m:Y),L w+(k:Y)⟫_ℝ := rfl

theorem extendedForm_symmetric (state test : X × M) :
    extendedForm M L state test = extendedForm M L test state := by
  rcases state with ⟨x,m⟩
  rcases test with ⟨w,k⟩
  simp only [extendedForm_apply,real_inner_comm]

theorem extendedForm_diagonal (x : X) (m : M) :
    extendedForm M L (x,m) (x,m) = ‖x‖^2+‖L x+(m:Y)‖^2 := by
  simp only [extendedForm_apply,real_inner_self_eq_norm_sq]

theorem product_norm_sq_le (x : X) (m : M) :
    ‖(x,m)‖^2 ≤ ‖x‖^2+‖m‖^2 := by
  change (max ‖x‖ ‖m‖)^2 ≤ _
  rcases le_total ‖x‖ ‖m‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖x‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖m‖]

theorem extendedForm_coercive : IsCoercive (extendedForm M L) := by
  let C := 3+2*‖L‖^2
  have hC : 0 < C := extended_energy_product_bound_constant_pos L
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  rintro ⟨x,m⟩
  have hb := (product_norm_sq_le M x m).trans
    (extended_energy_lower_product_bound M L x m)
  calc
    C⁻¹*‖(x,m)‖*‖(x,m)‖ = ‖(x,m)‖^2/C := by rw [div_eq_mul_inv]; ring
    _ ≤ extendedForm M L (x,m) (x,m) := by
      apply (div_le_iff₀ hC).mpr
      simpa only [extendedForm_diagonal,mul_comm] using hb

variable [CompleteSpace M] [CompleteSpace X]

def extendedSource : StrongDual ℝ X →L[ℝ] (X × M) :=
  (reducedSource M L).prod
    (-((M.orthogonalProjectionOnto.comp L).comp (reducedSource M L)))

@[simp] theorem extendedSource_apply (ell : StrongDual ℝ X) :
    extendedSource M L ell =
      (reducedSource M L ell,minimizingInteriorState M L (reducedSource M L ell)) := rfl

theorem extendedSource_equation (ell : StrongDual ℝ X) (test : X × M) :
    extendedForm M L (extendedSource M L ell) test = ell test.1 := by
  rcases test with ⟨w,k⟩
  rw [extendedSource_apply,extendedForm_apply,minimizingInteriorState_residual]
  have hd : L w+(k:Y) =
      residualLift M L w+(M.starProjection (L w)+(k:Y)) := by
    rw [residualLift_apply]
    abel
  have ho := M.starProjection_inner_eq_zero (L (reducedSource M L ell))
    (M.starProjection (L w)+(k:Y))
    (M.add_mem (M.starProjection_apply_mem (L w)) k.property)
  rw [hd,inner_add_right]
  have ho' : ⟪residualLift M L (reducedSource M L ell),
      M.starProjection (L w)+(k:Y)⟫_ℝ = 0 := ho
  rw [ho',add_zero]
  exact reducedSource_equation M L ell w

theorem extendedSource_unique (ell : StrongDual ℝ X) (state : X × M)
    (hs : ∀ test : X × M, extendedForm M L state test = ell test.1) :
    state = extendedSource M L ell := by
  exact PDE.Analysis.Variational.IsWeakSolution.unique
    (extendedForm M L) (extendedForm_coercive M L)
    (ell.comp (ContinuousLinearMap.fst ℝ X M)) hs (extendedSource_equation M L ell)

theorem extendedSource_exterior_readout :
    (ContinuousLinearMap.fst ℝ X M).comp (extendedSource M L) = reducedSource M L := by
  ext ell
  rfl

end WeightedCalderon.ExteriorHilbert
end
