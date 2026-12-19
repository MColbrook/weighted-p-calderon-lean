module

public import ProjectedPotentialJetBounds
public import ProjectedPotentialSmoothNested
public import RestrictedTensorSourceLinear
public import SmoothDistributionJetMap

/-! GENUINE compact-source to classical word CLM of the actual normalized projected potential, with no supplied regularity/jet-bound/continuity premise. Explicit actual matrix source PDE and real nested geometry suffice; every source has a constructed true smooth reading. Metric specialization derives that PDE separately. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_projectedPotential_classical_word_CLM_nested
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
    (b : List (Fin n)) (x : E) (hx : x ∈ (O : Set E))
    (hforce : ∀ (f : 𝓓_{H}(E,ℝ)) (ψ : 𝓓(Ω,ℝ)),
      restrictedMultipliedTensorProjection hn S Z Ω T w hw
        (TestFunction.ofSupportedIn hHZ f) (matrixTestOperator a ha Ω ψ) =
        ∫ y, (f y*ρ y)*ψ y ∂volume.restrict (Ω : Set E)) :
    ∃ J : 𝓓_{H}(E,ℝ) →L[ℝ] ℝ,
      (∀ f : 𝓓_{H}(E,ℝ), ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (O : Set E) ∧
        (restrictedMultipliedTensorProjection hn S Z Ω T w hw (TestFunction.ofSupportedIn hHZ f)).comp
          (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ∧
        J f = PDE.iteratedPartialDeriv b u x) ∧
      (∀ (f : 𝓓_{H}(E,ℝ)) (u : E → ℝ), ContDiffOn ℝ ∞ u (O : Set E) →
        (restrictedMultipliedTensorProjection hn S Z Ω T w hw (TestFunction.ofSupportedIn hHZ f)).comp
          (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ →
        J f = PDE.iteratedPartialDeriv b u x) := by
  let P := restrictedMultipliedTensorProjectionStageLinear hn S Z Ω T H hHZ w hw
  have hsm (f : 𝓓_{H}(E,ℝ)) : ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (O : Set E) ∧
      (P f).comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ :=
    exists_projectedPotential_smooth_nested Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK
      V hV hVc hVΩ U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV
      W hW hOW hχW hAnnulus S Z hΩS T H hHZ ρ hρ w hw f (hforce f)
  obtain ⟨r,C,hC,hbound⟩ := exists_projectedPotential_local_word_uniform_bound
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus
    hposO S Z hΩS T H hHZ ρ hρ w hw b x hx
  obtain ⟨J,hJ⟩ := exists_supported_smooth_reading_jet_CLM_of_proved_bounds
    Ω O H b x hx P hsm r C hC
      (fun f u hu hr => hbound f (hforce f) u hu hr)
  refine ⟨J,?_,hJ⟩
  intro f
  obtain ⟨u,hu,hr⟩ := hsm f
  exact ⟨u,hu,hr,hJ f u hu hr⟩

end WeightedCalderon.DistributionRegularity
end
