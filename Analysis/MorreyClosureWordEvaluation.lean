module
public import MorreyClassicalWordEvaluation

/-! Genuine Morrey derivative readouts equal classical derivatives on the
ENTIRE closure for any actual global smooth representative. Interior
identification is already proved by weak-derivative uniqueness; continuity
of BOTH true functions extends that equality to the closure.
This is an actual boundary jet identification used by the comparison
Poisson residual solve. Codex AI; attributed
pinned PDEAtlas Morrey/word identities and Mathlib closure calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SobolevLift
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n r : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable [Boundary.C1ExtensionAtlas n Ω]

theorem morreySourceDerivativeEvaluation_classical_word_closure
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (b : List (Fin n)) (hb : b.length+1 ≤ r)
    (L : F →L[ℝ] WkpSpaceOn n r (ENNReal.ofReal p) Ω) (z : F)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ ∞ v)
    (hrep : v =ᵐ[domainMeasure n Ω] baseRepresentative (L z))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Ω) :
    morreySourceDerivativeEvaluation hp hpq b.reverse
        (by simpa only [List.length_reverse] using hb) L x z =
      PDE.iteratedPartialDeriv b v x := by
  have heq : EqOn
      (fun y => morreySourceDerivativeEvaluation hp hpq b.reverse
        (by simpa only [List.length_reverse] using hb) L y z)
      (PDE.iteratedPartialDeriv b v) Ω :=
    fun y hy => morreySourceDerivativeEvaluation_classical_word hp hpq b hb L z
      v hv.contDiffOn hrep y hy
  have hc : Continuous
      (fun y => morreySourceDerivativeEvaluation hp hpq b.reverse
        (by simpa only [List.length_reverse] using hb) L y z) :=
    (morreySourceDerivativeOperator hp hpq b.reverse
      (by simpa only [List.length_reverse] using hb) L z).continuous
  exact heq.closure hc (PDE.contDiff_top_iteratedPartialDeriv hv b).continuous hx

end WeightedCalderon.SobolevLift
