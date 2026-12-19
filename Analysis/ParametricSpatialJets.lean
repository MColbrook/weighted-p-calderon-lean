module
public import MultilinearCoordinateReadout
public import Proof.CalderonN.JointCoefficientSmoothness

/-! Actual standard spatial jets of a genuinely jointly smooth family remain
jointly smooth in their true multilinear-map norms. Coordinate derivatives are
the actual PDE words; finite bounded reconstruction proves the norm-topology
claim. Codex AI; attributed OpenAICalderon joint calculus
and the checked Mathlib finite-coordinate reconstruction are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiff_parametric_spatial_word
    (τ : P × Space n → ℝ) (hτ : ContDiff ℝ ∞ τ) (b : List (Fin n)) :
    ContDiff ℝ ∞ (fun z : P × Space n =>
      PDE.iteratedPartialDeriv b (fun x => τ (z.1,x)) z.2) := by
  induction b with
  | nil => exact hτ
  | cons i b ih =>
    exact CalderonN.Elliptic.Strict.jointSmooth_pd
      (F := fun t x => PDE.iteratedPartialDeriv b (fun y => τ (t,y)) x) ih i

theorem contDiff_parametric_standard_spatial_jet
    (τ : P × Space n → ℝ) (hτ : ContDiff ℝ ∞ τ) (k : ℕ) :
    ContDiff ℝ ∞ (fun z : P × Space n =>
      iteratedFDeriv ℝ k (fun x => τ (z.1,x)) z.2) := by
  apply contDiff_multilinear_of_coordinatewise
  intro q
  have hc := contDiff_parametric_spatial_word τ hτ (List.ofFn q)
  convert hc using 1
  funext z
  exact iteratedFDeriv_coordinate_eq_word (fun x => τ (z.1,x))
    (hτ.comp (contDiff_const.prodMk contDiff_id)) q z.2

end WeightedCalderon.DistributionRegularity
