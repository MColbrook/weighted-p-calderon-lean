module

public import HarmonicDistributionL2Bound
public import HarmonicDistributionDerivativeBound
public import DistributionH1Restriction
public import NativeMatrixTestRestriction
public import NativeMatrixHarmonicSmooth

/-! True harmonic native distributions have actual local H1 representatives
and the genuine all-H10 homogeneous weak matrix equation. Value and derivative
bounds are DERIVED by the proved inverse/annulus argument; actual Riesz weak
coordinate reconstruction then yields the native graph. No H1 or weak PDE is
assumed. Explicit nested-cutoff and coefficient hypotheses remain visible.
AI-author Codex AI; H1 reconstruction by Codex AI and pinned
Mathlib/PDEAtlas elliptic foundations are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_harmonic_distribution_local_native_H1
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
    ∃ u : WkpSpaceOn n 1 2 (O : Set E),
      T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O (wkpBaseCoordinateCLM u : E → ℝ)
          (volume.restrict (O : Set E)) ⊤ ∧
      IsInteriorWeakDivergenceSolution
        (fun i j => restrictDerivLp hOΩ (A i j)) 0 u := by
  obtain ⟨C₀,hvalue,_⟩ := exists_harmonic_distribution_local_L2_bound
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus T hT
  have hd : ∀ i : Fin n, ∃ C : ℝ≥0, ∀ φ : 𝓓(O,ℝ),
      ‖T (enlargeNativeTest hOΩ (nativeCoordinateTest i φ))‖ ≤
        (C : ℝ)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
    intro i
    exact exists_harmonic_distribution_derivative_test_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus T hT i
  choose C hC using hd
  obtain ⟨u,_,_,hrep⟩ :=
    exists_distribution_local_native_H1_of_enlarged_coordinate_test_bounds
      O Ω hOΩ T C₀ C hvalue hC
  refine ⟨u,hrep,?_⟩
  apply nativeH1_matrix_harmonic_of_distribution O
    (fun i j => restrictDerivLp hOΩ (A i j)) a ha hs
    (fun i j => (restrictDerivLp_apply_ae hOΩ (A i j)).trans
      (ae_mono (domainMeasure_le hOΩ) (hArep i j))) u _ hrep
  exact harmonic_distribution_restrict O Ω hOΩ a ha T hT

end WeightedCalderon.DistributionRegularity
end
