module
public import PhysicalH1DiffeomorphismEnergy
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
import Mathlib.Tactic

/-! The two genuine bounded Sobolev pullbacks through an actual
bounded smooth chart and inverse are real inverses on the WHOLE H1
class. Actual value representatives and QMP plus weak-derivative
uniqueness prove the identities, not a supplied graph inverse.
Codex AI; PDEAtlas bounded pullback and
base uniqueness, Mathlib continuous linear equivalence reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables MeasureTheory Set Filter
open scoped Sobolev ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {E : OpenPartialHomeomorph (X n) (X n)}

theorem actual_H1_pullback_inverse_left
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hSource : Bornology.IsBounded E.source) (hTarget : Bornology.IsBounded E.target)
    (u : WkpSpaceOn n 1 2 E.target) :
    boundedW1pPullbackCLM hEi hE hSource
      (boundedW1pPullbackCLM hE hEi hTarget u)=u := by
  apply WkpSpaceOn.ext_of_base_ae E.open_target
  have hInner := boundedW1pPullbackCLM_base_ae hE hEi hTarget u
  have hComp := (quasiMeasurePreserving_partialHomeomorph hEi hE).ae_eq_comp hInner
  filter_upwards [boundedW1pPullbackCLM_base_ae hEi hE hSource
      (boundedW1pPullbackCLM hE hEi hTarget u),
    hComp,ae_restrict_mem E.open_target.measurableSet] with y ho hi hy
  exact ho.trans (hi.trans (congrArg (baseRepresentative u) (E.right_inv hy)))

theorem actual_H1_pullback_inverse_right
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hSource : Bornology.IsBounded E.source) (hTarget : Bornology.IsBounded E.target)
    (u : WkpSpaceOn n 1 2 E.source) :
    boundedW1pPullbackCLM hE hEi hTarget
      (boundedW1pPullbackCLM hEi hE hSource u)=u := by
  exact actual_H1_pullback_inverse_left (E := E.symm) hEi hE hTarget hSource u

theorem exists_actual_bounded_H1_pullback_equiv
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hSource : Bornology.IsBounded E.source) (hTarget : Bornology.IsBounded E.target) :
    ∃ T : WkpSpaceOn n 1 2 E.target ≃L[ℝ] WkpSpaceOn n 1 2 E.source,
      (T : WkpSpaceOn n 1 2 E.target → WkpSpaceOn n 1 2 E.source)=
        boundedW1pPullbackCLM hE hEi hTarget ∧
      (T.symm : WkpSpaceOn n 1 2 E.source → WkpSpaceOn n 1 2 E.target)=
        boundedW1pPullbackCLM hEi hE hSource := by
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal)) hE hEi hTarget
  let Q := boundedW1pPullbackCLM (p := (2 : ENNReal)) hEi hE hSource
  let T : WkpSpaceOn n 1 2 E.target ≃L[ℝ] WkpSpaceOn n 1 2 E.source :=
    { toFun := P
      invFun := Q
      map_add' := P.map_add
      map_smul' := P.map_smul
      left_inv := actual_H1_pullback_inverse_left hE hEi hSource hTarget
      right_inv := actual_H1_pullback_inverse_right hE hEi hSource hTarget
      continuous_toFun := P.continuous
      continuous_invFun := Q.continuous }
  exact ⟨T,rfl,rfl⟩

end WeightedCalderon.GreenSource
