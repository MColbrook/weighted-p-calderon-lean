module

public import DistributionH1Restriction
public import PDE.Spaces.Sobolev.GraphSpace.Norms

/-! True quantitative norm of the ACTUAL constructed H1 distribution reading.
The original value/coordinate-test bounds construct all L2 weak coordinates;
the genuine first-order native graph norm is bounded by their finite sum.
No H1 representative/norm certificate is supplied. AI author Codex
Codex AI; root actual Riesz/H1 construction and pinned PDEAtlas
Apache-2.0 first-order ambient norm theorem are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions NNReal
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_distribution_local_native_H1_norm_bound
    (O Ω : Opens E) (hOΩ : O ≤ Ω) (T : 𝓓'(Ω,ℝ))
    (C₀ : ℝ≥0) (C : Fin n → ℝ≥0)
    (hT : ∀ φ : 𝓓(O,ℝ), ‖T (enlargeNativeTest hOΩ φ)‖ ≤
      (C₀ : ℝ)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖)
    (hD : ∀ i (φ : 𝓓(O,ℝ)),
      ‖T (enlargeNativeTest hOΩ (nativeCoordinateTest i φ))‖ ≤
        (C i : ℝ)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :
    ∃ W : WkpSpaceOn n 1 2 (O : Set E),
      ‖W‖ ≤ (C₀ : ℝ)+∑ i, (C i : ℝ) ∧
      T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O (wkpBaseCoordinateCLM W : E → ℝ)
          (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨W,hb,hd,hrep⟩ :=
    exists_distribution_local_native_H1_of_enlarged_coordinate_test_bounds
      O Ω hOΩ T C₀ C hT hD
  refine ⟨W,?_,hrep⟩
  change ‖W.val‖ ≤ _
  apply (ambient_norm_le_base_add_sum_deriv W.val).trans
  apply add_le_add
  · exact hb
  · exact Finset.sum_le_sum (fun i _ => hd i)

end WeightedCalderon.DistributionRegularity
end
