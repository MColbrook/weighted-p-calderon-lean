module
public import PDE.DistributionTheory.TestFunction.IntegrationByParts
import Mathlib.Tactic

/-! True compact-test formal adjointness for the literal scalar matrix
divergence. Two genuine integrations by parts retain all signs and require no
Green or inverse certificate. Smoothness can subsequently be localized by true
compact germs. PDEAtlas and Mathlib Apache-2.0 calculus is reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem scalar_coefficient_compact_second_IBP
    (a u phi : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (i j : Fin n) :
    (∫ x, u x * (-PDE.partialDeriv i (fun y => a y * PDE.partialDeriv j phi y) x)) =
      ∫ x, phi x * (-PDE.partialDeriv j (fun y => a y * PDE.partialDeriv i u y) x) := by
  have hdphi : ContDiff ℝ ∞ (PDE.partialDeriv j phi) :=
    PDE.contDiff_top_partialDeriv hphi
  have hdu : ContDiff ℝ ∞ (PDE.partialDeriv i u) :=
    PDE.contDiff_top_partialDeriv hu
  have hcompact : HasCompactSupport (fun x => a x * PDE.partialDeriv j phi x) :=
    (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_left
  have h1 := PDE.Analysis.integral_mul_partialDeriv_eq_neg
    (f := fun x => a x * PDE.partialDeriv j phi x) (g := u) i
    ((ha.mul hdphi).of_le (by simp)) (hu.of_le (by simp)) hcompact
  have h2 := PDE.Analysis.integral_mul_partialDeriv_eq_neg
    (f := phi) (g := fun x => a x * PDE.partialDeriv i u x) j
    (hphi.of_le (by simp)) ((ha.mul hdu).of_le (by simp)) hc
  have he1 :
      (∫ x, u x * (-PDE.partialDeriv i (fun y => a y * PDE.partialDeriv j phi y) x)) =
      -(∫ x, PDE.partialDeriv i (fun y => a y * PDE.partialDeriv j phi y) x * u x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  have he2 :
      (∫ x, phi x * (-PDE.partialDeriv j (fun y => a y * PDE.partialDeriv i u y) x)) =
      -(∫ x, phi x * PDE.partialDeriv j (fun y => a y * PDE.partialDeriv i u y) x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  have hmid :
      (∫ x, a x * PDE.partialDeriv j phi x * PDE.partialDeriv i u x) =
      ∫ x, PDE.partialDeriv j phi x * (a x * PDE.partialDeriv i u x) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  rw [he1,he2]
  linarith

end WeightedCalderon.DistributionRegularity
