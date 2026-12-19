module
public import NewtonianAbsoluteMass
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Exact translated Newtonian ball integrals, with true integrability.
The translation acts on actual indicator functions and preserves Haar measure.
New AI assembly Codex AI; PDEAtlas/Mathlib Apache-2.0 reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem ball_indicator_translate_sub (f : E → ℝ) (q : E) (r : ℝ) :
    (fun x => (ball (0 : E) r).indicator f (x-q)) =
      (ball q r).indicator (fun x => f (x-q)) := by
  funext x
  have hm : x-q ∈ ball (0 : E) r ↔ x ∈ ball q r := by
    simp only [mem_ball,dist_eq_norm,sub_zero]
  by_cases hx : x ∈ ball q r
  · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h => hx (hm.mp h)),indicator_of_notMem hx]

theorem native_translated_ball_integral
    (f : E → ℝ) (q : E) (r : ℝ) :
    (∫ x in ball q r,f (x-q)) = ∫ x in ball (0 : E) r,f x := by
  have h := integral_sub_right_eq_self (μ := volume) ((ball (0 : E) r).indicator f) q
  rw [ball_indicator_translate_sub,integral_indicator measurableSet_ball,
    integral_indicator measurableSet_ball] at h
  exact h

theorem exists_newtonian_absolute_mass_every_ball
    (hn : 3 ≤ n) :
    ∃ I : ℝ,0 ≤ I ∧ ∀ (q : E) (r : ℝ),0<r →
      IntegrableOn (fun x => |fundamentalSolution n (x-q)|) (ball q r) ∧
      (∫ x in ball q r,|fundamentalSolution n (x-q)|) = r^2*I := by
  obtain ⟨I,hI,hIr⟩ := exists_newtonian_absolute_mass_ball hn
  refine ⟨I,hI,fun q r hr => ?_⟩
  obtain ⟨hint,heq⟩ := hIr r hr
  have htranslate := (hint.integrable_indicator measurableSet_ball).comp_sub_right q
  rw [ball_indicator_translate_sub] at htranslate
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp htranslate,?_⟩
  exact (native_translated_ball_integral (fun x => |fundamentalSolution n x|) q r).trans heq

end WeightedCalderon.DistributionRegularity
