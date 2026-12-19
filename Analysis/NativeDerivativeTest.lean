module

public import NativeCompactTestSource

/-! True coordinate-derivative compact tests, their actual L2 sources and
literal all-H10 integration by parts. The distribution derivative is never
assumed to be an L2 function. This test identity will identify the constructed
H^{-1} derivative-source inverse with the actual smooth derivative-test solve.
AI-author Codex AI; reuses Mathlib actual lineDerivCLM and
PDEAtlas weak derivative identities plus the attributed TauCeti test map. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def nativeCoordinateTest {Ω : Opens E} (i : Fin n) (φ : 𝓓(Ω,ℝ)) : 𝓓(Ω,ℝ) :=
  TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (EuclideanSpace.single i 1) φ

 theorem nativeCoordinateTest_apply {Ω : Opens E}
    (i : Fin n) (φ : 𝓓(Ω,ℝ)) (x : E) :
    nativeCoordinateTest i φ x = PDE.partialDeriv i (φ : E → ℝ) x := by
  change (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤)
    ℝ (EuclideanSpace.single i 1) φ : 𝓓(Ω,ℝ)) x = _
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rfl

 def nativeCoordinateSource (Ω : Opens E) (i : Fin n) (φ : 𝓓(Ω,ℝ)) :
    DerivLp n 2 (Ω : Set E) :=
  nativeCompactTestSource (Ω : Set E) (globalizeNativeTest (nativeCoordinateTest i φ))

 theorem nativeCoordinateSource_ae (Ω : Opens E) (i : Fin n) (φ : 𝓓(Ω,ℝ)) :
    (nativeCoordinateSource Ω i φ : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] PDE.partialDeriv i (φ : E → ℝ) := by
  filter_upwards [nativeCompactTestSource_ae (Ω : Set E)
    (globalizeNativeTest (nativeCoordinateTest i φ))] with x hx
  change nativeCoordinateSource Ω i φ x = nativeCoordinateTest i φ x at hx
  exact hx.trans (nativeCoordinateTest_apply i φ x)

 theorem nativeCoordinateSource_load (Ω : Opens E) (i : Fin n)
    (φ : 𝓓(Ω,ℝ)) (W : H¹₀((Ω : Set E))) :
    loadFunctional (nativeCoordinateSource Ω i φ) W =
      -⟪nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ),
        derivCoordCLM i W⟫_ℝ := by
  have hw := W.val.property (singleDerivIndex n i)
  have hs : tsupport (globalizeNativeTest φ : E → ℝ) ⊆ (Ω : Set E) := φ.tsupport_subset
  have hg : (globalizeNativeTest φ : E → ℝ) = φ := rfl
  have hb0 : ((W.val : WkpAmbientOn n 1 2 (Ω : Set E)) (baseIndex n 1)) = baseCoordCLM W := rfl
  have hd0 : ((W.val : WkpAmbientOn n 1 2 (Ω : Set E)) (singleDerivIndex n i)) = derivCoordCLM i W := rfl
  have ht := hw (globalizeNativeTest φ) hs
  have hi : (∫ x, baseCoordCLM W x * PDE.partialDeriv i (φ : E → ℝ) x
      ∂SobolevSpace.domainMeasure n (Ω : Set E)) =
        -(∫ x, derivCoordCLM i W x * φ x
          ∂SobolevSpace.domainMeasure n (Ω : Set E)) := by
    simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv,List.length_cons,
      List.length_nil,Nat.zero_add,pow_one,neg_one_mul,TestFunction.toFun_eq_coe,hg,hb0,hd0] using ht
  rw [loadFunctional_eq_integral]
  calc
    _ = ∫ x, baseCoordCLM W x * PDE.partialDeriv i (φ : E → ℝ) x
        ∂SobolevSpace.domainMeasure n (Ω : Set E) := by
      apply integral_congr_ae
      filter_upwards [nativeCoordinateSource_ae Ω i φ] with x hx
      rw [hx,mul_comm]
    _ = _ := hi
    _ = -⟪nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ),
        derivCoordCLM i W⟫_ℝ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [nativeCompactTestSource_ae (Ω : Set E) (globalizeNativeTest φ)]
        with x hx
      rw [hx]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm,hg]


end WeightedCalderon.DistributionRegularity
end
