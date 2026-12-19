module

public import WeightedProjectedResidual
public import HarmonicDistributionSmoothNested
public import NativeResidualRecovery

/-! CONSTRUCT actual SAME normalized projected-potential smooth readings on the fixed inner open set from the literal source PDE. The true weighted inverse and true harmonic residual regularity supply all readings. No desired smoothness input/certificate. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_projectedPotential_smooth_nested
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
    (S Z : Opens E) (hΩS : Ω ≤ S) (T : 𝓓'(nativeProductDomain S Z,ℝ))
    (H : Compacts E) (hHZ : (H : Set E) ⊆ (Z : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (Z : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (f : 𝓓_{H}(E,ℝ))
    (hforce : ∀ ψ : 𝓓(Ω,ℝ), restrictedMultipliedTensorProjection hn S Z Ω T w hw
      (TestFunction.ofSupportedIn hHZ f) (matrixTestOperator a ha Ω ψ) =
      ∫ y, (f y*ρ y)*ψ y ∂volume.restrict (Ω : Set E)) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (O : Set E) ∧
      (restrictedMultipliedTensorProjection hn S Z Ω T w hw
        (TestFunction.ofSupportedIn hHZ f)).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ := by
  have hH := weightedProjectedResidual_harmonic Ω hn hΩb A hA a ha hs hArep
    S Z T H hHZ ρ hρ w hw f hforce
  obtain ⟨u,hu,_hpu,hrep⟩ := exists_harmonic_distribution_smooth_nested
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus _ hH
  obtain ⟨v,hv,hvrep⟩ := weightedMatrixSourceValueCLM_exists_smooth
    Ω hn hΩb A hA a (fun i j => (ha i j).contDiffOn) hArep Z H hHZ ρ hρ f
  refine ⟨u+v,hu.add (hv.mono hOΩ),?_⟩
  exact native_distribution_recover_from_residual_L2_reading Ω O hOΩ
    (restrictedMultipliedTensorProjection hn S Z Ω T w hw (TestFunction.ofSupportedIn hHZ f))
    (weightedMatrixSourceValueCLM Ω hn hΩb A hA Z H hHZ ρ hρ f) u v hu hv hrep hvrep

end WeightedCalderon.DistributionRegularity
end
