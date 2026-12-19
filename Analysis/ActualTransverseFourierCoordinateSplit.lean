module
public import ActualComplexProductPositive
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! The actual first-two/transverse coordinate splitting used by D118.
Its coordinate formulas and volume preservation are derived, not assumed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory
open WeightedCalderon.WeakProblem
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualFirstTwoSplit (m : ℕ) : Space (2+m) ≃L[ℝ] Space 2 × Space m :=
  EuclideanSpace.finAddEquivProd

def actualTwoOneSplit : Space 2 ≃L[ℝ] Space 1 × Space 1 :=
  EuclideanSpace.finAddEquivProd (n := 1) (m := 1)

def actualProductCoordinateSplit (m : ℕ) :
    Space (2+m) ≃L[ℝ] (Space 1 × Space 1) × Space m :=
  (actualFirstTwoSplit m).trans
    (ContinuousLinearEquiv.prodCongr actualTwoOneSplit (ContinuousLinearEquiv.refl ℝ (Space m)))

theorem actualFirstTwoSplit_symm_left (m : ℕ) (u : Space 2) (z : Space m) (i : Fin 2) :
    (actualFirstTwoSplit m).symm (u,z) (Fin.castAdd m i) = u i := by
  simp [actualFirstTwoSplit,actualTwoOneSplit,actualProductCoordinateSplit,
    EuclideanSpace.finAddEquivProd,EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl

theorem actualFirstTwoSplit_symm_right (m : ℕ) (u : Space 2) (z : Space m) (i : Fin m) :
    (actualFirstTwoSplit m).symm (u,z) (Fin.natAdd 2 i) = z i := by
  simp [actualFirstTwoSplit,actualTwoOneSplit,actualProductCoordinateSplit,
    EuclideanSpace.finAddEquivProd,EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl

theorem actualProductCoordinateSplit_symm_first (m : ℕ) (a b : Space 1) (z : Space m) :
    (actualProductCoordinateSplit m).symm ((a,b),z) (Fin.castAdd m (0 : Fin 2)) = a 0 := by
  simp [actualFirstTwoSplit,actualTwoOneSplit,actualProductCoordinateSplit,
    EuclideanSpace.finAddEquivProd,EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl

theorem actualProductCoordinateSplit_symm_second (m : ℕ) (a b : Space 1) (z : Space m) :
    (actualProductCoordinateSplit m).symm ((a,b),z) (Fin.castAdd m (1 : Fin 2)) = b 0 := by
  simp [actualFirstTwoSplit,actualTwoOneSplit,actualProductCoordinateSplit,
    EuclideanSpace.finAddEquivProd,EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl

theorem actualProductCoordinateSplit_symm_transverse
    (m : ℕ) (a b : Space 1) (z : Space m) (i : Fin m) :
    (actualProductCoordinateSplit m).symm ((a,b),z) (Fin.natAdd 2 i) = z i := by
  simp [actualFirstTwoSplit,actualTwoOneSplit,actualProductCoordinateSplit,
    EuclideanSpace.finAddEquivProd,EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl

theorem actualFinAddSplit_measurePreserving (r s : ℕ) :
    MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := r) (m := s)).toHomeomorph.toMeasurableEquiv := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.symm : Fin (r+s) ≃ Fin r ⊕ Fin s)
  have h1 := e.measurePreserving
  have h2 := (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin s => ℝ)).measurePreserving
  have h3 := WithLp.volume_preserving_ofLp (Space r) (Space s)
  exact h3.comp (h2.comp h1)

theorem actualFirstTwoSplit_measurePreserving (m : ℕ) :
    MeasurePreserving (actualFirstTwoSplit m).toHomeomorph.toMeasurableEquiv :=
  actualFinAddSplit_measurePreserving 2 m

theorem actualTwoOneSplit_measurePreserving :
    MeasurePreserving actualTwoOneSplit.toHomeomorph.toMeasurableEquiv :=
  actualFinAddSplit_measurePreserving 1 1

theorem actualProductCoordinateSplit_measurePreserving (m : ℕ) :
    MeasurePreserving (actualProductCoordinateSplit m).toHomeomorph.toMeasurableEquiv := by
  have h1 := actualFirstTwoSplit_measurePreserving m
  have h2 := actualTwoOneSplit_measurePreserving.prod
    (MeasurePreserving.id (volume : Measure (Space m)))
  exact h2.comp h1

end WeightedCalderon.TransverseFourier
end
