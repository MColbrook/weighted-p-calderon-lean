module
public import ActualPartialAngularFourierCompactFamily
public import Mathlib.Analysis.Distribution.TestFunction
/-! Generic actual compact test construction for the genuine partial transform.
Kept on abstract normed parameter spaces to avoid native concrete-instance
normalization in the analytic proof. No new premise is introduced. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

def actualPartialAngularFourierTestFunction
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) :
    TestFunction (⊤ : TopologicalSpace.Opens P) ℂ (⊤ : ℕ∞) where
  toFun := fun p => actualPartialAngularFourier f p ξ
  contDiff' := by
    change ContDiff ℝ ∞ (fun p : P => actualPartialAngularFourier f p ξ)
    have hcomp := (actualPartialAngularFourier_contDiff (P := P) (ι := ι) f hf hc).comp
      (show ContDiff ℝ ∞ (fun p : P => (p,ξ)) from
        contDiff_id.prodMk contDiff_const)
    simpa only [Function.comp_def] using hcomp
  hasCompactSupport' := actualPartialAngularFourier_hasCompactSupport f hc ξ
  tsupport_subset' := Set.subset_univ _

theorem actualPartialAngularFourierTestFunction_apply
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : T) (p : P) :
    actualPartialAngularFourierTestFunction f hf hc ξ p = actualPartialAngularFourier f p ξ := rfl

end WeightedCalderon.TransverseFourier
end
