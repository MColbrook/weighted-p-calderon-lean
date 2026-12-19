module

public import LocalNativeTestMultiplier
public import LocalEllipticDistributionSmooth

/-! True density normalization of native distributions. The reciprocal of an
actual locally smooth nonvanishing density acts by a genuine continuous LF test
multiplier. Its inverse, restriction transport and smooth-reading recovery are
proved, retaining the exact density and Euclidean measure. No measure/operator
identification, global extension or regularity certificate is supplied.
AI-author Codex AI; Mathlib native distributions, actual
Bochner function embeddings and the proved local LF multiplier are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def densityNormalizeDistribution
    (hn : 0 < n) (S : Opens E) (ρ : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (T : 𝓓'(S,ℝ)) : 𝓓'(S,ℝ) :=
  T.comp (localNativeTestMultiplier hn S (fun x => (ρ x)⁻¹) (hρ.inv hρne))

theorem localNativeTestMultiplier_inverse
    (hn : 0 < n) (S : Opens E) (ρ : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (φ : 𝓓(S,ℝ)) :
    localNativeTestMultiplier hn S (fun x => (ρ x)⁻¹) (hρ.inv hρne)
      (localNativeTestMultiplier hn S ρ hρ φ) = φ := by
  ext x
  change (φ x*ρ x)*(ρ x)⁻¹ = φ x
  by_cases hx : x ∈ (S : Set E)
  · rw [mul_assoc,mul_inv_cancel₀ (hρne x hx),mul_one]
  · have hφ : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    simp only [hφ,zero_mul]

theorem densityNormalizeDistribution_cancel
    (hn : 0 < n) (S : Opens E) (ρ : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (T : 𝓓'(S,ℝ)) :
    (densityNormalizeDistribution hn S ρ hρ hρne T).comp
      (localNativeTestMultiplier hn S ρ hρ) = T := by
  ext φ
  change T (localNativeTestMultiplier hn S (fun x => (ρ x)⁻¹) (hρ.inv hρne)
    (localNativeTestMultiplier hn S ρ hρ φ)) = T φ
  rw [localNativeTestMultiplier_inverse hn S ρ hρ hρne φ]

theorem densityNormalizeDistribution_restrict
    (hn : 0 < n) (O S : Opens E) (hOS : O ≤ S) (ρ : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (T : 𝓓'(S,ℝ)) :
    (densityNormalizeDistribution hn S ρ hρ hρne T).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      densityNormalizeDistribution hn O ρ (hρ.mono hOS)
        (fun x hx => hρne x (hOS hx))
        (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ))) := by
  ext φ
  change T (localNativeTestMultiplier hn S (fun x => (ρ x)⁻¹) (hρ.inv hρne)
    (TestFunction.monoCLM ℝ φ)) =
    T (TestFunction.monoCLM ℝ (localNativeTestMultiplier hn O
      (fun x => (ρ x)⁻¹) ((hρ.mono hOS).inv (fun x hx => hρne x (hOS hx))) φ))
  rw [← enlargeNativeTest_eq_monoCLM hOS,
    ← enlargeNativeTest_eq_monoCLM hOS]
  congr 1

theorem densityNormalizeDistribution_reading
    (hn : 0 < n) (S : Opens E) (ρ : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (S : Set E))
    (hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0) (T : 𝓓'(S,ℝ))
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f (S : Set E))
    (hrep : densityNormalizeDistribution hn S ρ hρ hρne T =
      Distribution.ofFun S f (volume.restrict (S : Set E)) ⊤) :
    T = Distribution.ofFun S (fun x => ρ x*f x) (volume.restrict (S : Set E)) ⊤ := by
  have hfl : LocallyIntegrableOn f (S : Set E) (volume.restrict (S : Set E)) :=
    hf.continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  have hrfl : LocallyIntegrableOn (fun x => ρ x*f x) (S : Set E)
      (volume.restrict (S : Set E)) :=
    (hρ.mul hf).continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  ext φ
  have hc := congrArg (fun U : 𝓓'(S,ℝ) => U φ)
    (densityNormalizeDistribution_cancel hn S ρ hρ hρne T)
  change densityNormalizeDistribution hn S ρ hρ hρne T
    (localNativeTestMultiplier hn S ρ hρ φ) = T φ at hc
  rw [hrep,Distribution.ofFun_apply hfl] at hc
  rw [← hc,Distribution.ofFun_apply hrfl]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (φ x*ρ x)*f x = φ x*(ρ x*f x)
    ring)

end WeightedCalderon.DistributionRegularity
end
