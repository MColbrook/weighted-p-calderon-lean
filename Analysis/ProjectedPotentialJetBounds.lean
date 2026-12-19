module

public import WeightedResidualJetBounds
public import WeightedMatrixSourceJets
public import NativeResidualReadings
public import LocalClassicalWordAlgebra

/-! DERIVED finite source-seminorm bounds for ORIGINAL classical jets of genuine smooth projected-potential readings, including points INSIDE source support. Actual smooth solve subtraction, true harmonic residual bounds and local reading identities discharge the estimate. Literal source PDE and actual geometry remain explicit for subsequent metric specialization. Codex AI. -/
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

theorem exists_projectedPotential_local_word_uniform_bound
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
    (hposO : ∀ x ∈ (O : Set E), Matrix.PosDef (fun i j => a i j x))
    (S Z : Opens E) (hΩS : Ω ≤ S) (T : 𝓓'(nativeProductDomain S Z,ℝ))
    (H : Compacts E) (hHZ : (H : Set E) ⊆ (Z : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (Z : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (b : List (Fin n)) (x : E) (hx : x ∈ (O : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓓_{H}(E,ℝ)),
        (∀ ψ : 𝓓(Ω,ℝ), restrictedMultipliedTensorProjection hn S Z Ω T w hw
          (TestFunction.ofSupportedIn hHZ f) (matrixTestOperator a ha Ω ψ) =
          ∫ y, (f y*ρ y)*ψ y ∂volume.restrict (Ω : Set E)) →
        ∀ (u : E → ℝ), ContDiffOn ℝ ∞ u (O : Set E) →
          (restrictedMultipliedTensorProjection hn S Z Ω T w hw
            (TestFunction.ofSupportedIn hHZ f)).comp
            (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
            Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ →
          ‖PDE.iteratedPartialDeriv b u x‖ ≤
            C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ H)) f) := by
  obtain ⟨r,C,hC,hR⟩ := exists_weightedProjectedResidual_local_word_uniform_bound
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus
    hposO S Z hΩS T H hHZ ρ hρ w hw b x hx
  obtain ⟨s,D,hD,hS⟩ := exists_weightedMatrixSource_classical_word_seminorm_bound
    Ω hn hΩb A hA a (fun i j => (ha i j).contDiffOn) hArep Z H hHZ ρ hρ b x (hOΩ hx)
  refine ⟨max r s,C+D,add_nonneg hC hD,?_⟩
  intro f hforce u hu hrep
  obtain ⟨v,hv,hvrep⟩ := weightedMatrixSourceValueCLM_exists_smooth
    Ω hn hΩb A hA a (fun i j => (ha i j).contDiffOn) hArep Z H hHZ ρ hρ f
  have hresrep := native_distribution_subtract_L2_smooth_reading Ω O hOΩ
    (restrictedMultipliedTensorProjection hn S Z Ω T w hw (TestFunction.ofSupportedIn hHZ f))
    (weightedMatrixSourceValueCLM Ω hn hΩb A hA Z H hHZ ρ hρ f) u v hu hv hrep hvrep
  have hbR := hR f hforce (u-v) (hu.sub (hv.mono hOΩ)) hresrep
  have hbS := hS f v hv hvrep
  have he : PDE.iteratedPartialDeriv b u x =
      PDE.iteratedPartialDeriv b (u-v) x + PDE.iteratedPartialDeriv b v x := by
    have := iteratedPartialDeriv_add_on_of_contDiffOn O b (u-v) v
      (hu.sub (hv.mono hOΩ)) (hv.mono hOΩ) x hx
    simpa only [sub_add_cancel] using this
  let N := (((Finset.Iic (max r s)).sup
    (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ H)) f)
  have hr' : ‖PDE.iteratedPartialDeriv b (u-v) x‖ ≤ C*N :=
    hbR.trans (mul_le_mul_of_nonneg_left
      (supportedTest_order_seminorm_mono H (le_max_left r s) f) hC)
  have hs' : ‖PDE.iteratedPartialDeriv b v x‖ ≤ D*N :=
    hbS.trans (mul_le_mul_of_nonneg_left
      (supportedTest_order_seminorm_mono H (le_max_right r s) f) hD)
  rw [he]
  calc
    _ ≤ ‖PDE.iteratedPartialDeriv b (u-v) x‖ + ‖PDE.iteratedPartialDeriv b v x‖ := norm_add_le _ _
    _ ≤ C*N+D*N := add_le_add hr' hs'
    _ = _ := by ring

end WeightedCalderon.DistributionRegularity
end
