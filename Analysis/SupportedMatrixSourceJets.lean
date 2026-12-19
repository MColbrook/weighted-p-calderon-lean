module

public import SupportedTestSobolev
public import MatrixSourceMorreyEvaluation
public import SmoothBallAtlas
public import OpenBallLocalization
public import SupportedCLMOrderBound

/-! GENUINE continuous source-to-classical-jet maps for the actual matrix solve.
Every fixed-support smooth source embeds continuously into the real finite
Sobolev forcing space; the actual higher-order source lift/Morrey map yields the
original coordinate word of ANY true smooth reading. Genuine ball geometry
constructs the C2 atlas at arbitrary interior points. A finite source-seminorm
bound follows from actual continuity, not a certificate. AI author Codex
Codex AI; all attributed PDEAtlas/Mathlib/native source proofs reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrixSource_supported_word_CLM_on
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (hVatlas : letI : Fact (0 < n) := ⟨hn⟩; C2BoundaryAtlas n V)
    (K : Compacts E) (b : List (Fin n)) (x : E) (hx : x ∈ V) :
    ∃ J : 𝓓_{K}(E,ℝ) →L[ℝ] ℝ,
      ∀ (φ : 𝓓_{K}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v V →
        v =ᵐ[SobolevSpace.domainMeasure n V]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA
              (nativeCompactTestSource (Ω : Set E)
                (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ))).val) : E → ℝ) →
        J φ = PDE.iteratedPartialDeriv b v x := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure n (Ω : Set E)) :=
    isFiniteMeasure_domainMeasure_of_isBounded hΩb
  let q := b.length+n+1
  obtain ⟨J,hJ⟩ := exists_matrixSource_classical_word_evaluation
    Ω hn hΩb A hA a ha hArep V hV hVc hVΩ hVatlas b x hx
  let B := supportedTestSobolevCLM (Ω : Set E) K q
  refine ⟨J.comp B,?_⟩
  intro φ v hv hrep
  let φg := TestFunction.ofSupportedIn
    (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ
  have hbase : wkpBaseCoordinateCLM (B φ) = nativeCompactTestSource (Ω : Set E) φg := by
    change wkpBaseCoordinateCLM (supportedTestSobolevCLM (Ω : Set E) K q φ) = _
    rw [supportedTestSobolevCLM_apply]
    apply Lp.ext
    exact (native_globalTest_base_ae (Ω : Set E) φg q).trans
      (nativeCompactTestSource_ae (Ω : Set E) φg).symm
  apply hJ (B φ) v hv
  rw [hbase]
  exact hrep

theorem exists_matrixSource_supported_word_CLM
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (b : List (Fin n)) (x : E) (hx : x ∈ (Ω : Set E)) :
    ∃ J : 𝓓_{K}(E,ℝ) →L[ℝ] ℝ,
      ∀ (φ : 𝓓_{K}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (Ω : Set E) →
        v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA
              (nativeCompactTestSource (Ω : Set E)
                (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ))).val) : E → ℝ) →
        J φ = PDE.iteratedPartialDeriv b v x := by
  letI : Fact (0 < n) := ⟨hn⟩
  obtain ⟨R,V,hR,hball,hxV,_hVb,hVc,hVΩ⟩ :=
    exists_bounded_open_ball_localization Ω x hx
  have hVA : C2BoundaryAtlas n (V : Set E) := by
    rw [hball]
    exact nativeBallC2Atlas x hR
  obtain ⟨J,hJ⟩ := exists_matrixSource_supported_word_CLM_on
    Ω hn hΩb A hA a ha hArep V V.isOpen hVc hVΩ hVA K b x hxV
  refine ⟨J,?_⟩
  intro φ v hv hrep
  have hVsub : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  exact hJ φ v (hv.mono hVsub) (ae_mono (domainMeasure_le hVsub) hrep)

theorem exists_matrixSource_supported_word_seminorm_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (b : List (Fin n)) (x : E) (hx : x ∈ (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓓_{K}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (Ω : Set E) →
        v =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA
              (nativeCompactTestSource (Ω : Set E)
                (TestFunction.ofSupportedIn (show (K : Set E) ⊆ (⊤ : Opens E) by simp) φ))).val) : E → ℝ) →
        ‖PDE.iteratedPartialDeriv b v x‖ ≤
          C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) := by
  obtain ⟨J,hJ⟩ := exists_matrixSource_supported_word_CLM Ω hn hΩb A hA a ha hArep K b x hx
  obtain ⟨r,C,hC,hbound⟩ := exists_supported_CLM_order_seminorm_bound K J
  refine ⟨r,C,hC,?_⟩
  intro φ v hv hrep
  rw [← hJ φ v hv hrep]
  exact hbound φ

end WeightedCalderon.DistributionRegularity
end
