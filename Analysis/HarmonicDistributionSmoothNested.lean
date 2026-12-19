module

public import HarmonicDistributionNativeH1
public import NativeH1DistributionSmooth

/-! Native elliptic harmonic distributions are genuinely smooth under the
explicit actual nested-cutoff and smooth symmetric elliptic coefficient data.
The distribution first acquires an actual H1 graph and true weak equation,
then genuine local elliptic regularity/gluing constructs ONE smooth reading.
No regularity, source inverse, or distribution representative is assumed.
Arbitrary local geometry/coefficient realization is a separate next bridge.
AI-author Codex AI; actual H1 reconstruction by Codex AI and
pinned PDEAtlas/Mathlib foundations retain attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_harmonic_distribution_smooth_nested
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
    (T : 𝓓'(Ω,ℝ))
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
      (∀ x ∈ (O : Set E), CalderonN.Elliptic.Lop a f x = 0) ∧
      T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨u,hrep,hu⟩ := exists_harmonic_distribution_local_native_H1
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus T hT
  exact nativeH1_harmonic_distribution_smooth O hn
    (fun i j => restrictDerivLp hOΩ (A i j)) (hA.restrict hOΩ) a
    (fun i j => (ha i j).contDiffOn)
    (fun i j => (restrictDerivLp_apply_ae hOΩ (A i j)).trans
      (ae_mono (domainMeasure_le hOΩ) (hArep i j))) u hu _ hrep

end WeightedCalderon.DistributionRegularity
end
