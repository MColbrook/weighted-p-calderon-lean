module

public import FlattenDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual leading flattening diffeomorphism in every Euclidean dimension

The coordinate splitting below is explicit. It preserves the first two
coordinates and the ordered transverse coordinates; the source map is
then conjugated through this fixed continuous-linear equivalence.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def splitWaveCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗ[ℝ] ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) where
  toFun x := ((x 0, x 1), WithLp.toLp 2 (fun i : Fin n => x i.succ.succ))
  invFun y := WithLp.toLp 2 (Fin.cases y.1.1 (Fin.cases y.1.2 y.2))
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨a, b⟩, z⟩
    ext <;> rfl
  map_add' x y := by ext <;> rfl
  map_smul' c x := by ext <;> rfl

def splitWaveCoordinatesCL (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
  (splitWaveCoordinates n).toContinuousLinearEquiv

def euclideanFlatten (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (splitWaveCoordinatesCL n).symm
    (profileFlatten p hp h ((splitWaveCoordinatesCL n) x).1, ((splitWaveCoordinatesCL n) x).2)

def euclideanFlattenInverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (splitWaveCoordinatesCL n).symm
    (profileFlattenInverse p hp h ((splitWaveCoordinatesCL n) y).1, ((splitWaveCoordinatesCL n) y).2)

@[simp] theorem euclideanFlatten_first (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlatten n p hp h x 0 = x 0 + h * flattenShift p hp (x 1 / h) := rfl

@[simp] theorem euclideanFlatten_second (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlatten n p hp h x 1 = h * flattenPhase p hp (x 1 / h) := rfl

@[simp] theorem euclideanFlatten_transverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    euclideanFlatten n p hp h x i.succ.succ = x i.succ.succ := rfl

theorem euclideanFlatten_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ ∞ (euclideanFlatten n p hp h) := by
  exact (splitWaveCoordinatesCL n).symm.contDiff.comp
    (((profileFlatten_contDiff p hp h).comp
      (contDiff_fst.comp (splitWaveCoordinatesCL n).contDiff)).prodMk
      (contDiff_snd.comp (splitWaveCoordinatesCL n).contDiff))

theorem euclideanFlattenInverse_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ ∞ (euclideanFlattenInverse n p hp h) := by
  exact (splitWaveCoordinatesCL n).symm.contDiff.comp
    (((profileFlattenInverse_contDiff p hp h).comp
      (contDiff_fst.comp (splitWaveCoordinatesCL n).contDiff)).prodMk
      (contDiff_snd.comp (splitWaveCoordinatesCL n).contDiff))

def euclideanFlattenHomeomorph (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₜ EuclideanSpace ℝ (Fin (n + 2)) :=
  (splitWaveCoordinatesCL n).toHomeomorph.trans
    (((profileFlattenHomeomorph p hp h hh).prodCongr (Homeomorph.refl _)).trans
      (splitWaveCoordinatesCL n).symm.toHomeomorph)

theorem euclideanFlatten_left_inverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    Function.LeftInverse (euclideanFlattenInverse n p hp h) (euclideanFlatten n p hp h) :=
  (euclideanFlattenHomeomorph n p hp h hh).left_inv

theorem euclideanFlatten_right_inverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0) :
    Function.RightInverse (euclideanFlattenInverse n p hp h) (euclideanFlatten n p hp h) :=
  (euclideanFlattenHomeomorph n p hp h hh).right_inv

theorem euclideanFlatten_uniform_bilipschitz (n : ℕ) (p : ℝ) (hp : 1 < p) :
    ∃ C D : NNReal, ∀ h : ℝ, h ≠ 0 →
      LipschitzWith C (euclideanFlatten n p hp h) ∧
      LipschitzWith D (euclideanFlattenInverse n p hp h) := by
  have hS := (splitWaveCoordinatesCL n).toContinuousLinearMap.lipschitzWith
  have hI := (splitWaveCoordinatesCL n).symm.toContinuousLinearMap.lipschitzWith
  let C₀ := max (1 + flattenShiftLip p hp) (flattenPhaseLip p hp)
  let D₀ := max (1 + flattenShiftLip p hp * flattenInverseLip p hp) (flattenInverseLip p hp)
  refine ⟨‖(splitWaveCoordinatesCL n).symm.toContinuousLinearMap‖₊ * max C₀ 1 *
      ‖(splitWaveCoordinatesCL n).toContinuousLinearMap‖₊,
    ‖(splitWaveCoordinatesCL n).symm.toContinuousLinearMap‖₊ * max D₀ 1 *
      ‖(splitWaveCoordinatesCL n).toContinuousLinearMap‖₊, fun h hh => ?_⟩
  constructor
  · have hF := ((profileFlatten_lipschitz p hp h hh).comp LipschitzWith.prod_fst).prodMk
      (LipschitzWith.prod_snd (α := ℝ × ℝ) (β := EuclideanSpace ℝ (Fin n)))
    simpa only [mul_one, mul_assoc, Function.comp_apply] using! (hI.comp hF).comp hS
  · have hF := ((profileFlattenInverse_lipschitz p hp h hh).comp LipschitzWith.prod_fst).prodMk
      (LipschitzWith.prod_snd (α := ℝ × ℝ) (β := EuclideanSpace ℝ (Fin n)))
    simpa only [mul_one, mul_assoc, Function.comp_apply] using! (hI.comp hF).comp hS

end

end WeightedCalderon.Profile
