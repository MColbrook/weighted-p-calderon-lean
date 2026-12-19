module
public import NativeL1ReadingOrderZero
public import UniformHarmonicDistributionReadings

/-! Uniform smooth SAME-distribution harmonic readings from actual compact L1 mass.
The order-zero budget is derived from the genuine reading and the actual integral.
ONE constant precedes every distribution, mass and rough reading. No continuity
of the rough reading or smooth dependence on an external pole is required.
Reuse: the attributed native H1 reconstruction, uniform elliptic jet bounds and
PDEAtlas regularity in UniformHarmonicDistributionReadings. New assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_harmonic_distribution_local_smooth_reading_uniform_L1_mass_bound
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
    (P : Set E) (hPc : IsCompact P) (hPO : P⊆(O : Set E))
    (hposO : ∀ x∈(O : Set E),Matrix.PosDef (fun i j => a i j x)) :
    ∃ C : ℝ,0≤C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ),0≤M →
      ∀ H : E → ℝ,LocallyIntegrableOn H U →
      (T.comp (TestFunction.monoCLM ℝ :
        𝓓(⟨U,hU⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
        Distribution.ofFun ⟨U,hU⟩ H (volume.restrict U) ⊤) →
      (∫ x in (L : Set E),‖H x‖)≤M →
      (∀ ψ : 𝓓(Ω,ℝ),T (matrixTestOperator a ha Ω ψ)=0) →
      ∃ v : E → ℝ,ContDiffOn ℝ ∞ v (O : Set E) ∧
        (∀ x∈(O : Set E),CalderonN.Elliptic.Lop a v x=0) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
          Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ∧
        ∀ x∈P,‖v x‖≤M*C := by
  obtain ⟨C,hC,hSmooth⟩ :=
    exists_harmonic_distribution_local_smooth_reading_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK
      V hV hVc hVΩ U hU hUc hUV hKU hpos L hLU
      χ hχ hχc hχV W hW hOW hχW hAnnulus 0 0 P hPc hPO hposO
  refine ⟨C,hC,?_⟩
  intro T M hM H hH hRead hMass hHarmonic
  let Ua : Opens E := ⟨U,hU⟩
  have hUΩ : U⊆(Ω : Set E) :=
    subset_closure.trans (hUV.trans (subset_closure.trans hVΩ))
  have hFinite := nativeFiniteOrderBound_zero_of_L1_reading Ua Ω hUΩ L hLU
    (hLU.trans hUΩ) T H hH hRead M hM hMass
  obtain ⟨v,hv,hPDE,hRep,hJet⟩ := hSmooth T M hM hFinite hHarmonic
  refine ⟨v,hv,hPDE,hRep,?_⟩
  intro x hx
  simpa only [norm_iteratedFDeriv_zero] using hJet x hx

end WeightedCalderon.DistributionRegularity
