module
public import NativeDensityNormalization
import Mathlib.Tactic

/-! Reciprocal-density normalization removes the TRUE smooth density from an
actual weighted native function distribution. Used only on genuine smooth
punctured readings, with no column integrability across a pole inferred.
New assembly: Codex AI; Mathlib Apache-2.0 native integration reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem densityNormalizeDistribution_ofFun_weighted
    (hn : 0 < n) (S : Opens E) (rho : E → ℝ)
    (hrho : ContDiffOn ℝ ∞ rho (S : Set E))
    (hrho0 : ∀ x ∈ (S : Set E),rho x ≠ 0)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f (S : Set E)) :
    densityNormalizeDistribution hn S rho hrho hrho0
      (Distribution.ofFun S (fun x => rho x * f x) (volume.restrict (S : Set E)) ⊤) =
      Distribution.ofFun S f (volume.restrict (S : Set E)) ⊤ := by
  have hfl : LocallyIntegrableOn f (S : Set E) (volume.restrict (S : Set E)) :=
    hf.continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  have hrfl : LocallyIntegrableOn (fun x => rho x * f x) (S : Set E)
      (volume.restrict (S : Set E)) :=
    (hrho.mul hf).continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  ext phi
  change Distribution.ofFun S (fun x => rho x * f x) (volume.restrict (S : Set E)) ⊤
    (localNativeTestMultiplier hn S (fun x => (rho x)⁻¹) (hrho.inv hrho0) phi) =
      Distribution.ofFun S f (volume.restrict (S : Set E)) ⊤ phi
  rw [Distribution.ofFun_apply hrfl,Distribution.ofFun_apply hfl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with x hx
  change (phi x * (rho x)⁻¹) * (rho x * f x) = phi x * f x
  field_simp [hrho0 x hx]

end WeightedCalderon.DistributionRegularity
