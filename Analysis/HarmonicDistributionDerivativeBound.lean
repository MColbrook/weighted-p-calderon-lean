module

public import DistributionStateErrorBound
public import MatrixSmoothSourceCutoffState
public import MatrixDerivativeSourceTest

/-! DERIVED all-test derivative-action bound for a true matrix-harmonic
native distribution. The true derivative-test source solve is identified by
all-H10 IBP with the constructed derivative dual-load inverse, so its H1 norm
is bounded by the UNDIFFERENTIATED test's L2 norm. Actual annular homogeneous
state regularity bounds the cutoff error in that H1 norm; the genuine harmonic
cutoff law then gives the derivative-action bound. No H1 regularity, weak
representative, derivative norm estimate or inverse certificate is assumed.
AI-author Codex AI; prior actual native elliptic, Riesz,
compact-test and distribution foundations retain their attribution. -/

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

 theorem exists_harmonic_distribution_derivative_test_bound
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
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0)
    (i : Fin n) :
    ∃ C : ℝ≥0, ∀ φ : 𝓓(O,ℝ),
      ‖T (enlargeNativeTest hOΩ (nativeCoordinateTest i φ))‖ ≤
        (C : ℝ)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
  let hVO : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  let hUO : U ⊆ (Ω : Set E) := (subset_closure.trans hUV).trans hVO
  let hχΩ : tsupport χ ⊆ (Ω : Set E) := hχV.trans hVO
  obtain ⟨C₀,hC₀,herror⟩ := exists_distribution_homogeneousState_cutoffError_bound
    Ω hn U hU hUO (fun i j => restrictDerivLp hUO (A i j)) a ha
    (fun i j => (restrictDerivLp_apply_ae hUO (A i j)).trans
      (ae_mono (domainMeasure_le hUO) (hArep i j))) hpos
    L hLU χ hχ hχc hχΩ W hW hχW hAnnulus T
  obtain ⟨C₁,hC₁,hsourceBound⟩ :=
    exists_matrixSource_derivativeTest_bound Ω hn hΩb A hA i
  refine ⟨⟨C₀*C₁,mul_nonneg hC₀ hC₁⟩,?_⟩
  intro φ
  let dφ := nativeCoordinateTest i φ
  let φg := globalizeNativeTest dφ
  have hφK : tsupport (φg : E → ℝ) ⊆ (K : Set E) :=
    dφ.tsupport_subset.trans hOK
  let F := compactNativeSource (Ω : Set E) K φg hφK
  let u := (matrixDirichletSource hn hΩb A hA
    (nativeCompactTestSource (Ω : Set E) φg)).val
  obtain ⟨b,hb,hrep,hsource⟩ := exists_matrixSource_global_cutoff_state
    Ω hn hΩb A hA a ha hArep V hV hVc hVΩ U hU hUc hUV χ hχc hχV φg
  have heq := (matrixDirichletSource_interiorWeak Ω hn hΩb A hA F.val).restrict
    hU hUO
  rw [matrixSource_restrict_zero Ω K U hU hUO hKU F] at heq
  have hsource' : EqOn (fun x => -CalderonN.Elliptic.Lop a b x)
      (enlargeNativeTest hOΩ dφ : E → ℝ) (tsupport χ) := hsource
  have hχφ : EqOn χ (fun _ => (1 : ℝ))
      (Function.support (enlargeNativeTest hOΩ dφ : E → ℝ)) := by
    intro x hx
    change dφ x ≠ 0 at hx
    exact (hχW x (hOW (dφ.tsupport_subset (subset_tsupport _ hx)))).eq_of_nhds
  rw [harmonic_distribution_cutoff_identity a ha hs Ω T hT
    χ hχ hχc hχΩ b hb (enlargeNativeTest hOΩ dφ) hsource' hχφ,norm_neg]
  have he := herror u b hb hrep heq
  have hnorm : ‖u‖ = ‖matrixDirichletSource hn hΩb A hA
      (nativeCompactTestSource (Ω : Set E)
        (globalizeNativeTest (nativeCoordinateTest i φ)))‖ := rfl
  rw [hnorm] at he
  calc
    _ ≤ C₀ * ‖matrixDirichletSource hn hΩb A hA
        (nativeCompactTestSource (Ω : Set E)
          (globalizeNativeTest (nativeCoordinateTest i φ)))‖ := he
    _ ≤ C₀*(C₁*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :=
      mul_le_mul_of_nonneg_left (hsourceBound O hOΩ φ) hC₀
    _ = (C₀*C₁)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by ring


end WeightedCalderon.DistributionRegularity
end
