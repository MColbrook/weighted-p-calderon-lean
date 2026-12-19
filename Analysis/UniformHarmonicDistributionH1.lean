module

public import UniformHarmonicDistributionBounds
public import DistributionH1NormBound
public import HarmonicDistributionNativeH1

/-! DERIVED quantitative actual H1 reading for every true harmonic distribution
with a fixed order-bound. Geometry/order choose C BEFORE every T and M; all
value/derivative-test bounds, finite graph norm, weak equation and SAME-T identity
are proved. No H1/regularity certificate. Codex AI;
root actual native Riesz/H1 and pinned PDEAtlas first-order graph norms reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_harmonic_distribution_local_native_H1_uniform_finite_order_bound
    (Ω O : Opens E) (hOΩ : O ≤ Ω)
    (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (hOK : (O : Set E) ⊆ (K : Set E))
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (U : Set E) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ V)
    (W : Set E) (hW : IsOpen W) (hOW : (O : Set E) ⊆ W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E))
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
      nativeFiniteOrderBound Ω L (hLU.trans ((subset_closure.trans hUV).trans
        (subset_closure.trans hVΩ))) r T M →
      (∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0) →
      ∃ u : WkpSpaceOn n 1 2 (O : Set E), ‖u‖ ≤ M*C ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O (wkpBaseCoordinateCLM u : E → ℝ)
            (volume.restrict (O : Set E)) ⊤ ∧
        IsInteriorWeakDivergenceSolution
          (fun i j => restrictDerivLp hOΩ (A i j)) 0 u := by
  obtain ⟨C₀,hC₀,hvalue⟩ :=
    exists_harmonic_distribution_local_L2_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus r
  have hd := fun i : Fin n =>
    exists_harmonic_distribution_derivative_test_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus r i
  choose C hC hD using hd
  refine ⟨C₀+∑ i, C i,add_nonneg hC₀ (Finset.sum_nonneg (fun i _ => hC i)),?_⟩
  intro T M hM hfinite hT
  let N₀ : ℝ≥0 := ⟨M*C₀,mul_nonneg hM hC₀⟩
  let N : Fin n → ℝ≥0 := fun i => ⟨M*C i,mul_nonneg hM (hC i)⟩
  obtain ⟨u,hu,hrep⟩ := exists_distribution_local_native_H1_norm_bound O Ω hOΩ T N₀ N
    (hvalue T M hM hfinite hT).1 (fun i => hD i T M hM hfinite hT)
  refine ⟨u,?_,hrep,?_⟩
  · change ‖u‖ ≤ M*C₀+∑ i, M*C i at hu
    simpa only [mul_add,Finset.mul_sum] using hu
  · apply nativeH1_matrix_harmonic_of_distribution O
      (fun i j => restrictDerivLp hOΩ (A i j)) a ha hs
      (fun i j => (restrictDerivLp_apply_ae hOΩ (A i j)).trans
        (ae_mono (domainMeasure_le hOΩ) (hArep i j))) u _ hrep
    exact harmonic_distribution_restrict O Ω hOΩ a ha T hT

end WeightedCalderon.DistributionRegularity
end
