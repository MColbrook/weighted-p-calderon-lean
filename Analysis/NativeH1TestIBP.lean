module

public import NativeDerivativeTest

/-! True first-order compact-test integration by parts for an ARBITRARY native
H1 state, and the actual native compact-test H10 derivative identification.
No zero trace of the state is assumed. The real weak derivative graph and
actual L2 test representatives prove the identities. AI-author Codex
Codex AI; native PDEAtlas and Mathlib/TauCeti attribution retained. -/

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

 theorem nativeH1_coordinate_test_IBP (Ω : Opens E)
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) (i : Fin n) (φ : 𝓓(Ω,ℝ)) :
    ⟪wkpBaseCoordinateCLM u,nativeCoordinateSource Ω i φ⟫_ℝ =
      -⟪wkpCoordinateCLM (singleDerivIndex n i) u,
        nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)⟫_ℝ := by
  have hw := u.property (singleDerivIndex n i)
  have hs : tsupport (globalizeNativeTest φ : E → ℝ) ⊆ (Ω : Set E) := φ.tsupport_subset
  have hg : (globalizeNativeTest φ : E → ℝ) = φ := rfl
  have hb0 : ((u : WkpAmbientOn n 1 2 (Ω : Set E)) (baseIndex n 1)) =
      wkpBaseCoordinateCLM u := rfl
  have hd0 : ((u : WkpAmbientOn n 1 2 (Ω : Set E)) (singleDerivIndex n i)) =
      wkpCoordinateCLM (singleDerivIndex n i) u := rfl
  have ht := hw (globalizeNativeTest φ) hs
  have hi : (∫ x, wkpBaseCoordinateCLM u x * PDE.partialDeriv i (φ : E → ℝ) x
      ∂SobolevSpace.domainMeasure n (Ω : Set E)) =
        -(∫ x, wkpCoordinateCLM (singleDerivIndex n i) u x * φ x
          ∂SobolevSpace.domainMeasure n (Ω : Set E)) := by
    simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv,List.length_cons,
      List.length_nil,Nat.zero_add,pow_one,neg_one_mul,TestFunction.toFun_eq_coe,
      hg,hb0,hd0] using ht
  calc
    _ = ∫ x, wkpBaseCoordinateCLM u x * PDE.partialDeriv i (φ : E → ℝ) x
        ∂SobolevSpace.domainMeasure n (Ω : Set E) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [nativeCoordinateSource_ae Ω i φ] with x hx
      rw [hx]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm]
    _ = _ := hi
    _ = -⟪wkpCoordinateCLM (singleDerivIndex n i) u,
        nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)⟫_ℝ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [nativeCompactTestSource_ae (Ω : Set E) (globalizeNativeTest φ)]
        with x hx
      rw [hx]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm,hg]

 def nativeTestH10 (Ω : Opens E) (φ : 𝓓(Ω,ℝ)) : H¹₀((Ω : Set E)) :=
  testFunctionToH10 ⟨globalizeNativeTest φ,φ.tsupport_subset⟩

 theorem nativeCoordinateSource_eq_deriv_nativeTestH10
    (Ω : Opens E) (i : Fin n) (φ : 𝓓(Ω,ℝ)) :
    nativeCoordinateSource Ω i φ = derivCoordCLM i (nativeTestH10 Ω φ) := by
  have hg : (globalizeNativeTest φ : E → ℝ) = φ := rfl
  apply Lp.ext
  filter_upwards [nativeCoordinateSource_ae Ω i φ,
    derivCoordCLM_testFunction_apply_ae i
      (⟨globalizeNativeTest φ,φ.tsupport_subset⟩ : TestFunctionOn n (Ω : Set E))]
      with x hx hy
  exact hx.trans (by simpa only [nativeTestH10,TestFunction.toFun_eq_coe,hg] using hy.symm)


end WeightedCalderon.DistributionRegularity
end
