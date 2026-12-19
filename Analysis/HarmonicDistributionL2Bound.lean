module

public import DistributionCutoffErrorBound
public import MatrixSmoothSourceCutoffState
public import NativeCompactTestSource

/-! A true harmonic distribution has a DERIVED local all-test L2 estimate and
an actual L2 representative under explicit genuine nested-cutoff geometry and
smooth symmetric uniformly elliptic coefficient data. The proof constructs the
actual source state, proves the real distribution cutoff identity and annular
error bound, proves the EXACT source/test norm identity, and applies genuine
Hahn-Banach/Riesz. No distribution L2 bound or representative is assumed.
This does not yet prove H1 or smooth elliptic regularity, and the explicit
nested geometry/local coefficient data still need to be constructed in the
arbitrary-local formulation. AI-author Codex AI; prior real
elliptic, Mathlib/TauCeti test and distribution foundations retain attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_harmonic_distribution_local_L2_bound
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
    ∃ C : ℝ≥0,
      (∀ φ : 𝓓(O,ℝ), ‖T (enlargeNativeTest hOΩ φ)‖ ≤
        (C : ℝ)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) ∧
      ∃ u : Lp ℝ 2 (volume.restrict (O : Set E)), ‖u‖ ≤ (C : ℝ) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O (u : E → ℝ) (volume.restrict (O : Set E)) ⊤ := by
  let hVO : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  let hUO : U ⊆ (Ω : Set E) := (subset_closure.trans hUV).trans hVO
  let hχΩ : tsupport χ ⊆ (Ω : Set E) := hχV.trans hVO
  obtain ⟨C,hC,herror⟩ := exists_distribution_matrixSource_cutoffError_bound
    Ω hn hΩb A hA a ha hArep K U hU hUO hKU hpos L hLU
    χ hχ hχc hχΩ W hW hχW hAnnulus T
  have hbound (φ : 𝓓(O,ℝ)) : ‖T (enlargeNativeTest hOΩ φ)‖ ≤
      C*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
    let φg := globalizeNativeTest φ
    have hφK : tsupport (φg : E → ℝ) ⊆ (K : Set E) :=
      φ.tsupport_subset.trans hOK
    let F := compactNativeSource (Ω : Set E) K φg hφK
    obtain ⟨b,hb,hrep,hsource⟩ := exists_matrixSource_global_cutoff_state
      Ω hn hΩb A hA a ha hArep V hV hVc hVΩ U hU hUc hUV χ hχc hχV φg
    have hsource' : EqOn (fun x => -CalderonN.Elliptic.Lop a b x)
        (enlargeNativeTest hOΩ φ : E → ℝ) (tsupport χ) := hsource
    have hχφ : EqOn χ (fun _ => (1 : ℝ))
        (Function.support (enlargeNativeTest hOΩ φ : E → ℝ)) := by
      intro x hx
      change φ x ≠ 0 at hx
      exact (hχW x (hOW (φ.tsupport_subset (subset_tsupport _ hx)))).eq_of_nhds
    rw [harmonic_distribution_cutoff_identity a ha hs Ω T hT
      χ hχ hχc hχΩ b hb (enlargeNativeTest hOΩ φ) hsource' hχφ,norm_neg]
    have he := herror F b hb hrep
    have hnorm : ‖F‖ = ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
      change ‖nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)‖ = _
      exact nativeCompactTestSource_norm_nativeTest O Ω hOΩ φ
    simpa only [hnorm] using he
  let Cn : ℝ≥0 := ⟨C,hC⟩
  refine ⟨Cn,hbound,?_⟩
  apply exists_distribution_L2_native O
    (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))) Cn
  intro φ
  change ‖T (TestFunction.monoCLM ℝ φ)‖ ≤ _
  rw [← enlargeNativeTest_eq_monoCLM hOΩ φ]
  exact hbound φ


end WeightedCalderon.DistributionRegularity
end
