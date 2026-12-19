module

public import UniformHarmonicDistributionH1
public import UniformHarmonicDistributionJets
public import NativeH1DistributionSmooth
public import PDE.Elliptic.Regularity.Coefficients.Restriction

/-! Construct actual smooth SAME-distribution readings before applying the true uniform jet estimate. No smooth-reading certificate is an input. Codex AI; prior attributed H1 and PDEAtlas regularity are reused. -/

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

theorem exists_harmonic_distribution_local_smooth_reading_uniform_finite_order_bound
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
    (r k : ℕ) (P : Set E) (hPc : IsCompact P) (hPO : P ⊆ (O : Set E))
    (hposO : ∀ x ∈ (O : Set E), Matrix.PosDef (fun i j => a i j x)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ),0 ≤ M →
      nativeFiniteOrderBound Ω L (hLU.trans ((subset_closure.trans hUV).trans
        (subset_closure.trans hVΩ))) r T M →
      (∀ ψ : 𝓓(Ω,ℝ),T (matrixTestOperator a ha Ω ψ) = 0) →
      ∃ v : E → ℝ,ContDiffOn ℝ ∞ v (O : Set E) ∧
        (∀ x ∈ (O : Set E),CalderonN.Elliptic.Lop a v x = 0) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ∧
        ∀ x ∈ P,‖iteratedFDeriv ℝ k v x‖ ≤ M*C := by
  obtain ⟨C0,hC0,hH1⟩ :=
    exists_harmonic_distribution_local_native_H1_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus r
  obtain ⟨C,hC,hJet⟩ :=
    exists_harmonic_distribution_local_jet_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus
      r k P hPc hPO hposO
  refine ⟨C,hC,?_⟩
  intro T M hM hFinite hHarmonic
  obtain ⟨u,hu,hRep,hWeak⟩ := hH1 T M hM hFinite hHarmonic
  let AO := fun i j => restrictDerivLp hOΩ (A i j)
  have hAO : AEUniformlyElliptic AO α := hA.restrict hOΩ
  have hAOrep : ∀ i j,(AO i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (O : Set E)] a i j :=
    fun i j => (restrictDerivLp_apply_ae hOΩ (A i j)).trans
      (ae_mono (domainMeasure_le hOΩ) (hArep i j))
  obtain ⟨v,hv,hpde,hvRep⟩ := nativeH1_harmonic_distribution_smooth
    O hn AO hAO a (fun i j => (ha i j).contDiffOn) hAOrep u hWeak
    (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))) hRep
  exact ⟨v,hv,hpde,hvRep,fun x hx =>
    hJet T M hM hFinite hHarmonic v hv hvRep x hx⟩

end WeightedCalderon.DistributionRegularity
end
