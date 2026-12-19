module

public import CompactPositiveMatrixEllipticity
public import SmoothSymmetricMatrixLocalization

/-! True local smooth SPD coefficient data have CONSTRUCTED globally smooth
symmetric germ extensions and actual native L-infinity coordinate classes with
DERIVED uniform AE ellipticity on every relatively compact open subset.
No native realization or lower-band certificate is an input. All dimensions
are retained. AI-author Codex AI; actual compact extrema,
cutoff germ and TauCeti/PDEAtlas native Lp constructions are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology Matrix.Norms.Elementwise
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_local_positive_matrix_native_data
    (S Ω : Opens E) (hΩc : IsCompact (closure (Ω : Set E)))
    (hΩS : closure (Ω : Set E) ⊆ (S : Set E))
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (hp : ∀ x ∈ (S : Set E), Matrix.PosDef (fun i j => a i j x)) :
    ∃ b : Fin n → Fin n → E → ℝ,
      (∀ i j, ContDiff ℝ ∞ (b i j)) ∧
      (∀ i j x, b i j x = b j i x) ∧
      (∀ x ∈ closure (Ω : Set E), ∀ i j, b i j =ᶠ[𝓝 x] a i j) ∧
      (∀ x ∈ (Ω : Set E), Matrix.PosDef (fun i j => b i j x)) ∧
      ∃ (α : ℝ) (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)),
        AEUniformlyElliptic A α ∧
        ∀ i j, (A i j : E → ℝ)
          =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] b i j := by
  obtain ⟨b,hb,hbs,hbg⟩ := exists_global_smooth_symmetric_matrix_germ
    (S : Set E) (closure (Ω : Set E)) S.isOpen hΩc hΩS a ha hs
  have hbeq (x : E) (hx : x ∈ closure (Ω : Set E)) :
      (fun i j => b i j x) = (fun i j => a i j x) := by
    funext i j
    exact (hbg x hx i j).eq_of_nhds
  have hbpos (x : E) (hx : x ∈ closure (Ω : Set E)) :
      Matrix.PosDef (fun i j => b i j x) := by
    rw [hbeq x hx]
    exact hp x (hΩS hx)
  have hbc : Continuous (fun x => (fun i j => b i j x)) :=
    continuous_pi (fun i => continuous_pi (fun j => (hb i j).continuous))
  obtain ⟨lo,hi,he⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (closure (Ω : Set E)) hΩc (fun x => fun i j => b i j x)
    hbc.continuousOn hbpos
  have heΩ := he.mono_set (show (Ω : Set E) ⊆ closure (Ω : Set E) from subset_closure)
  refine ⟨b,hb,hbs,hbg,(fun x hx => hbpos x (subset_closure hx)),lo,
    genericMatrixEntryLp Ω hbc heΩ,genericMatrixEntryLp_elliptic Ω hbc heΩ,?_⟩
  exact genericMatrixEntryLp_ae Ω hbc heΩ

end WeightedCalderon.DistributionRegularity
end
