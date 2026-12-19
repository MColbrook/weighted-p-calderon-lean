module

public import HarmonicDistributionSmoothNested
public import MatrixHarmonicCutoffGeometry

/-! A true native harmonic distribution has a CONSTRUCTED smooth reading near
every point under actual smooth symmetric SPD/native elliptic coefficient data.
All nested-cutoff/annulus geometry is constructed here, never supplied as an
analytic certificate. AI-author Codex AI; prior actual
distribution H1, elliptic regularity and geometric cutoff proofs are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrix_harmonic_distribution_smooth_near
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (hp : ∀ x ∈ (Ω : Set E), Matrix.PosDef (fun i j => a i j x))
    (T : 𝓓'(Ω,ℝ))
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0)
    (q : E) (hq : q ∈ (Ω : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ Ω ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), CalderonN.Elliptic.Lop a f x = 0) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨O,hqO,hOΩ,K,hOK,V,hV,hVc,hVΩ,U,hU,hUc,hUV,hKU,
    L,hLU,χ,hχ,hχc,hχV,W,hW,hOW,hχW,hAnnulus⟩ :=
      exists_matrix_harmonic_cutoff_geometry Ω q hq
  refine ⟨O,hqO,hOΩ,?_⟩
  apply exists_harmonic_distribution_smooth_nested
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU (fun x hx =>
      hp x (hVΩ (subset_closure (hUV (subset_closure hx)))))
    L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus T hT

end WeightedCalderon.DistributionRegularity
end
