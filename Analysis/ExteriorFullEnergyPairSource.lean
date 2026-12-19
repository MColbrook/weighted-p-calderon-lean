module
public import ExteriorEnergyHilbertSpace
public import ExteriorCommonCoerciveSource
import Mathlib.Tactic

/-! Arbitrary forcing on the TRUE coupled energy space. The usual product
has the sup norm; we solve instead on the existing closed Hilbert subspace
of the L2 product, retaining the literal exterior form B and the full
interior field Lx+m. This constructs an inverse for ALL pair functionals,
not merely functionals of the exterior coordinate.
Codex AI. Reuses Root's attributed closed energy
space/equivalence and pinned Mathlib/PDEAtlas Lax--Milgram (Apache-2.0).
Physical observation and Green initialization are separate applications. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (B : X →L[ℝ] X →L[ℝ] ℝ)
variable (M : Submodule ℝ Y) (L : X →L[ℝ] Y)

def fullEnergyCoerciveForm :
    energyPairSpace M L →L[ℝ] energyPairSpace M L →L[ℝ] ℝ :=
  (coerciveExtendedForm B M L).bilinearComp
    (energyPairEquiv M L).symm.toContinuousLinearMap
    (energyPairEquiv M L).symm.toContinuousLinearMap

theorem fullEnergyCoerciveForm_on_pairs (state test : X × M) :
    fullEnergyCoerciveForm B M L (energyPairEquiv M L state)
      (energyPairEquiv M L test) = coerciveExtendedForm B M L state test := by
  simp only [fullEnergyCoerciveForm,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]

theorem fullEnergyCoerciveForm_coercive (hB : IsCoercive B) :
    IsCoercive (fullEnergyCoerciveForm B M L) := by
  obtain ⟨β,hβ,hB⟩ := hB
  refine ⟨min β 1,lt_min hβ (by norm_num),?_⟩
  intro u
  obtain ⟨⟨x,m⟩,rfl⟩ := (energyPairEquiv M L).surjective u
  rw [fullEnergyCoerciveForm_on_pairs,coerciveExtendedForm_apply,
    real_inner_self_eq_norm_sq]
  have hn := energyPair_norm_sq M L x m
  have hx : min β 1 * ‖x‖^2 ≤ B x x := by
    calc
      _ ≤ β*‖x‖^2 := mul_le_mul_of_nonneg_right (min_le_left β 1) (sq_nonneg _)
      _ = β*‖x‖*‖x‖ := by ring
      _ ≤ _ := hB x
  have hy := mul_le_mul_of_nonneg_right (min_le_right β 1)
    (sq_nonneg ‖L x+(m:Y)‖)
  calc
    min β 1 * ‖energyPairEquiv M L (x,m)‖ * ‖energyPairEquiv M L (x,m)‖ =
        min β 1 * ‖energyPairEquiv M L (x,m)‖^2 := by ring
    _ = min β 1 * (‖x‖^2+‖L x+(m:Y)‖^2) := by rw [hn]
    _ = min β 1 * ‖x‖^2+min β 1 * ‖L x+(m:Y)‖^2 := by ring
    _ ≤ B x x+‖L x+(m:Y)‖^2 := add_le_add hx (by simpa only [one_mul] using hy)

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace M]

def fullEnergyDualPullback :
    StrongDual ℝ (X × M) →L[ℝ] StrongDual ℝ (energyPairSpace M L) :=
  (ContinuousLinearMap.compL ℝ (energyPairSpace M L) (X × M) ℝ).flip
    (energyPairEquiv M L).symm.toContinuousLinearMap

def fullEnergyPairSource (hB : IsCoercive B) :
    StrongDual ℝ (X × M) →L[ℝ] (X × M) :=
  (energyPairEquiv M L).symm.toContinuousLinearMap.comp
    ((PDE.Analysis.Variational.solveCLM (fullEnergyCoerciveForm B M L)
      (fullEnergyCoerciveForm_coercive B M L hB)).comp
        (fullEnergyDualPullback M L))

theorem fullEnergyPairSource_equation (hB : IsCoercive B)
    (ell : StrongDual ℝ (X × M)) (test : X × M) :
    coerciveExtendedForm B M L (fullEnergyPairSource B M L hB ell) test =
      ell test := by
  have h := PDE.Analysis.Variational.solve.isWeakSolution
    (fullEnergyCoerciveForm B M L)
    (fullEnergyCoerciveForm_coercive B M L hB)
    ((fullEnergyDualPullback M L) ell)
    (energyPairEquiv M L test)
  simpa only [fullEnergyCoerciveForm,fullEnergyPairSource,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    fullEnergyDualPullback,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,
    PDE.Analysis.Variational.solveCLM_apply] using h

theorem fullEnergyPairSource_unique (hB : IsCoercive B)
    (ell : StrongDual ℝ (X × M)) (state : X × M)
    (hs : ∀ test,coerciveExtendedForm B M L state test=ell test) :
    state=fullEnergyPairSource B M L hB ell :=
  PDE.Analysis.Variational.IsWeakSolution.unique
    (coerciveExtendedForm B M L) (coerciveExtendedForm_coercive B M L hB)
    ell hs (fullEnergyPairSource_equation B M L hB ell)

end WeightedCalderon.ExteriorHilbert
