module

public import BoundedFamilyEvaluation
public import MorreySourceEvaluation

/-! Actual Morrey jet images of a smooth Sobolev-valued family are
C-infinity in the parameter and jointly continuous in spatial/parameter
variables, including ambient representatives at boundary points.
Actual point parameter derivatives are the constructed bounded evaluation
functional applied to the true Banach derivative.
No spatial joint differentiability assertion or estimate certificate.
Codex AI; actual PDEAtlas Morrey/Holder operators
and Mathlib bounded evaluation retained with Apache-2.0 attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

set_option autoImplicit false

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n r : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Boundary.C1ExtensionAtlas n Ω]

theorem morreyFamily_contDiffOn
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (A : F →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (Q : Set E) (u : E → F) (hu : ContDiffOn ℝ ∞ u Q) :
    ContDiffOn ℝ ∞ (fun y => morreySourceDerivativeOperator hp hpq α hα A (u y)) Q :=
  (morreySourceDerivativeOperator hp hpq α hα A).contDiff.comp_contDiffOn hu

theorem morreyFamily_joint_continuousOn
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (A : F →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (Q : Set E) (u : E → F) (hu : ContDiffOn ℝ ∞ u Q) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × E =>
      morreySourceDerivativeOperator hp hpq α hα A (u z.2) z.1) (univ ×ˢ Q) :=
  Parametric.holderFamily_joint_continuousOn
    (finiteMorreyHolderExponent n p Fact.out hp) Q
    (morreySourceDerivativeOperator hp hpq α hα A) u hu

theorem morreyFamily_point_contDiffOn
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (A : F →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (Q : Set E) (u : E → F) (hu : ContDiffOn ℝ ∞ u Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞
      (fun y => morreySourceDerivativeOperator hp hpq α hα A (u y) x) Q :=
  (morreySourceDerivativeEvaluation hp hpq α hα A x).contDiff.comp_contDiffOn hu

theorem morreyFamily_point_hasFDerivAt
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (A : F →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (u : E → F) (u' : E →L[ℝ] F) (y : E) (hu : HasFDerivAt u u' y)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z => morreySourceDerivativeOperator hp hpq α hα A (u z) x)
      ((morreySourceDerivativeEvaluation hp hpq α hα A x).comp u') y :=
  (morreySourceDerivativeEvaluation hp hpq α hα A x).hasFDerivAt.comp y hu

end WeightedCalderon.SobolevLift
end
