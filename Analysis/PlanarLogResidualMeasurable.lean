module
public import PlanarLogResidualBound
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! True smoothness off the pole and a measurable zero extension of the actual
bounded planar residual. It retains the point value at the pole without
asserting smoothness there. New assembly: Codex AI.
PDEAtlas/Mathlib Apache-2.0 local calculus and measurability are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory PotentialTheory.Planar
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem contDiffOn_planarCoefficientResidual_off_pole
    (S : Set E) (hS : IsOpen S) (b : Fin 2 → Fin 2 → E → ℝ)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) S) :
    ContDiffOn ℝ ∞ (planarCoefficientResidual b) (S \ {0}) := by
  have hDb (i j : Fin 2) : ContDiffOn ℝ ∞ (PDE.partialDeriv i (b i j)) S := by
    simpa only [PDE.partialDeriv] using!
      ((hb i j).fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  have hGrad (j : Fin 2) : ContDiffOn ℝ ∞ (gradientKernel j) (S \ {0}) := by
    intro x hx
    exact (contDiffAt_gradientKernel j (by simpa using hx.2)).contDiffWithinAt
  have hHess (i j : Fin 2) : ContDiffOn ℝ ∞ (hessianKernel i j) (S \ {0}) := by
    intro x hx
    exact (contDiffAt_hessianKernel i j (by simpa using hx.2)).contDiffWithinAt
  unfold planarCoefficientResidual
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i hi
  apply ContDiffOn.sum
  intro j hj
  exact (((hDb i j).mono sdiff_subset).mul (hGrad j)).add
    (((hb i j).mono sdiff_subset).mul ((hHess i j).div_const Real.pi))

def planarResidualZeroExtension
    (S : Set E) (b : Fin 2 → Fin 2 → E → ℝ) (x : E) : ℝ := by
  classical
  exact if x ∈ S \ {0} then planarCoefficientResidual b x else 0

theorem measurable_planarResidualZeroExtension
    (S : Set E) (hS : IsOpen S) (b : Fin 2 → Fin 2 → E → ℝ)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) S) :
    Measurable (planarResidualZeroExtension S b) := by
  classical
  have hMeas := (contDiffOn_planarCoefficientResidual_off_pole S hS b hb).continuousOn.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : E => (0 : ℝ)) (S \ {0})ᶜ)
    (hS.measurableSet.diff (measurableSet_singleton (0 : E)))
  exact hMeas

theorem planarResidualZeroExtension_eqOn
    (S : Set E) (b : Fin 2 → Fin 2 → E → ℝ) :
    EqOn (planarResidualZeroExtension S b) (planarCoefficientResidual b) S := by
  intro x hx
  by_cases hz : x = 0
  · subst x
    simp only [planarResidualZeroExtension,mem_diff,mem_singleton_iff,not_true_eq_false,
      and_false,ite_false,planarCoefficientResidual_zero]
  · simp only [planarResidualZeroExtension,mem_diff,mem_singleton_iff,hx,hz,
      not_false_eq_true,and_self,ite_true]

end WeightedCalderon.DistributionRegularity
