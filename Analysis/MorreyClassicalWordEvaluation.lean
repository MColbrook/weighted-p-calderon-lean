module

public import MorreySourceEvaluation
public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.ClassicalBoundary
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Genuine bounded Morrey derivative evaluations equal ORIGINAL classical
coordinate words of every true smooth AE reading, at every interior point.
Actual AE/base identity, full support and germ differentiation prove the result;
the reversal in the pinned Morrey word convention is explicit. No evaluation or
weak/classical identification certificate. Codex AI;
PDEAtlas Apache-2.0 Morrey classical-word theorem and Mathlib full support reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.SobolevLift
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace Filter
open scoped ENNReal Sobolev ContDiff Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n r : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [hΩ : Boundary.C1ExtensionAtlas n Ω]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem morreySourceDerivativeEvaluation_classical_word
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (a : List (Fin n)) (ha : a.length+1 ≤ r)
    (L : F →L[ℝ] WkpSpaceOn n r (ENNReal.ofReal p) Ω) (z : F)
    (v : E → ℝ) (hv : ContDiffOn ℝ ∞ v Ω)
    (hrep : v =ᵐ[domainMeasure n Ω] baseRepresentative (L z))
    (x : E) (hx : x ∈ Ω) :
    morreySourceDerivativeEvaluation hp hpq a.reverse
        (by simpa only [List.length_reverse] using ha) L x z =
      PDE.iteratedPartialDeriv a v x := by
  have hr : 1 ≤ r := (Nat.le_add_left 1 a.length).trans ha
  let b : E → ℝ := fun y => morreySourceDerivativeOperator hp hpq [] hr L z y
  have hb : b =ᵐ[domainMeasure n Ω] baseRepresentative (L z) :=
    morreySourceBase_ae hp hpq hr L z
  have hbc : Continuous b := (morreySourceDerivativeOperator hp hpq [] hr L z).continuous
  have heq : EqOn v b Ω := Measure.eqOn_open_of_ae_eq
    (hrep.trans hb.symm) hΩ.isOpen hv.continuousOn hbc.continuousOn
  have he : v =ᶠ[nhds x] b := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact heq hy
  have hd := (he.iteratedPartialDeriv a).eq_of_nhds
  have hm := iteratedPartialDeriv_finiteMorreyDerivativeRepresentativeOn
    hp hpq [] a (by simpa using ha) (L z) hx
  rw [morreySourceDerivativeEvaluation_apply]
  simpa only [List.nil_append] using (hd.trans hm).symm

end WeightedCalderon.SobolevLift
end
