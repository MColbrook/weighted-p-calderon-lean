module

public import UniformDistributionCutoffError
public import HarmonicDistributionL2Bound
public import HarmonicDistributionDerivativeBound

/-! DERIVED uniform value/derivative-test bounds for genuine harmonic native
 distributions. Geometry and finite order choose the constant BEFORE every T
 and actual order-bound M. Actual cutoff source/state identities and original
 undifferentiated test norms prove the bounds. No H1/smoothness or continuity
 certificate is supplied. Codex AI; factors the
 separately attributed accepted proofs without changing them. -/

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

 theorem exists_harmonic_distribution_local_L2_uniform_finite_order_bound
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
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
      nativeFiniteOrderBound Ω L (hLU.trans ((subset_closure.trans hUV).trans
        (subset_closure.trans hVΩ))) r T M →
      (∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0) →
      (∀ φ : 𝓓(O,ℝ), ‖T (enlargeNativeTest hOΩ φ)‖ ≤
        (M*C)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) ∧
      ∃ u : Lp ℝ 2 (volume.restrict (O : Set E)), ‖u‖ ≤ M*C ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O (u : E → ℝ) (volume.restrict (O : Set E)) ⊤ := by
  let hVO : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  let hUO : U ⊆ (Ω : Set E) := (subset_closure.trans hUV).trans hVO
  let hχΩ : tsupport χ ⊆ (Ω : Set E) := hχV.trans hVO
  obtain ⟨C,hC,herrorAll⟩ := exists_matrixSource_cutoffError_uniform_finite_order_bound
    Ω hn hΩb A hA a ha hArep K U hU hUO hKU hpos L hLU
    χ hχ hχc hχΩ W hW hχW hAnnulus r
  refine ⟨C,hC,?_⟩
  intro T M hM hfinite hH
  have herror := herrorAll T M hM hfinite
  have hbound (φ : 𝓓(O,ℝ)) : ‖T (enlargeNativeTest hOΩ φ)‖ ≤
      (M*C)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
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
    rw [harmonic_distribution_cutoff_identity a ha hs Ω T hH
      χ hχ hχc hχΩ b hb (enlargeNativeTest hOΩ φ) hsource' hχφ,norm_neg]
    have he := herror F b hb hrep
    have hnorm : ‖F‖ = ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
      change ‖nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)‖ = _
      exact nativeCompactTestSource_norm_nativeTest O Ω hOΩ φ
    simpa only [hnorm] using he
  let Cn : ℝ≥0 := ⟨M*C,mul_nonneg hM hC⟩
  refine ⟨hbound,?_⟩
  apply exists_distribution_L2_native O
    (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))) Cn
  intro φ
  change ‖T (TestFunction.monoCLM ℝ φ)‖ ≤ _
  rw [← enlargeNativeTest_eq_monoCLM hOΩ φ]
  exact hbound φ

 theorem exists_harmonic_distribution_derivative_test_uniform_finite_order_bound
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
    (r : ℕ) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
      nativeFiniteOrderBound Ω L (hLU.trans ((subset_closure.trans hUV).trans
        (subset_closure.trans hVΩ))) r T M →
      (∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0) →
      ∀ φ : 𝓓(O,ℝ),
      ‖T (enlargeNativeTest hOΩ (nativeCoordinateTest i φ))‖ ≤
        (M*C)*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
  let hVO : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  let hUO : U ⊆ (Ω : Set E) := (subset_closure.trans hUV).trans hVO
  let hχΩ : tsupport χ ⊆ (Ω : Set E) := hχV.trans hVO
  obtain ⟨C₀,hC₀,herrorAll⟩ := exists_homogeneousState_cutoffError_uniform_finite_order_bound
    Ω hn U hU hUO (fun i j => restrictDerivLp hUO (A i j)) a ha
    (fun i j => (restrictDerivLp_apply_ae hUO (A i j)).trans
      (ae_mono (domainMeasure_le hUO) (hArep i j))) hpos
    L hLU χ hχ hχc hχΩ W hW hχW hAnnulus r
  obtain ⟨C₁,hC₁,hsourceBound⟩ :=
    exists_matrixSource_derivativeTest_bound Ω hn hΩb A hA i
  refine ⟨C₀*C₁,mul_nonneg hC₀ hC₁,?_⟩
  intro T M hM hfinite hH φ
  have herror := herrorAll T M hM hfinite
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
  rw [harmonic_distribution_cutoff_identity a ha hs Ω T hH
    χ hχ hχc hχΩ b hb (enlargeNativeTest hOΩ dφ) hsource' hχφ,norm_neg]
  have he := herror u b hb hrep heq
  have hnorm : ‖u‖ = ‖matrixDirichletSource hn hΩb A hA
      (nativeCompactTestSource (Ω : Set E)
        (globalizeNativeTest (nativeCoordinateTest i φ)))‖ := rfl
  rw [hnorm] at he
  calc
    _ ≤ (M*C₀) * ‖matrixDirichletSource hn hΩb A hA
        (nativeCompactTestSource (Ω : Set E)
          (globalizeNativeTest (nativeCoordinateTest i φ)))‖ := he
    _ ≤ (M*C₀)*(C₁*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :=
      mul_le_mul_of_nonneg_left (hsourceBound O hOΩ φ) (mul_nonneg hM hC₀)
    _ = (M*(C₀*C₁))*‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by ring

end WeightedCalderon.DistributionRegularity
end
