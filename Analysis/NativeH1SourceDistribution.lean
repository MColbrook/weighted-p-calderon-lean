module

public import NativeMatrixTestPairing

/-! A true inhomogeneous native H1 weak solution represents the actual source
distribution under the literal negative-divergence matrix test operator.
No ellipticity, smooth reading, inverse or distributional source certificate
is supplied. Codex AI, reusing the separately attributed genuine
native compact-test pairing, PDEAtlas weak load identity and Mathlib ofFun
calculus (Apache-2.0). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeTestH10_load_eq_integral
    (Ω : Opens E) (F : DerivLp n 2 (Ω : Set E)) (φ : 𝓓(Ω,ℝ)) :
    loadFunctional F (nativeTestH10 Ω φ) =
      ∫ x, F x * φ x ∂SobolevSpace.domainMeasure n (Ω : Set E) := by
  have hg : (globalizeNativeTest φ : E → ℝ) = φ := rfl
  change ⟪F,baseCoordCLM (nativeTestH10 Ω φ)⟫_ℝ = _
  simpa only [nativeTestH10,TestFunction.toFun_eq_coe,hg] using
    inner_base_testFunction_eq_integral F
      (⟨globalizeNativeTest φ,φ.tsupport_subset⟩ : TestFunctionOn n (Ω : Set E))

theorem nativeH1_matrix_source_distribution_action
    (Ω : Opens E) (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (F : DerivLp n 2 (Ω : Set E)) (u : WkpSpaceOn n 1 2 (Ω : Set E))
    (hu : IsInteriorWeakDivergenceSolution A F u) (φ : 𝓓(Ω,ℝ)) :
    (Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤) (matrixTestOperator a ha Ω φ) =
        ∫ x, F x * φ x ∂SobolevSpace.domainMeasure n (Ω : Set E) := by
  have hloc : LocallyIntegrableOn (wkpBaseCoordinateCLM u : E → ℝ) Ω
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (wkpBaseCoordinateCLM u)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hp := nativeH1_matrixTest_integral Ω A a ha hs hArep u φ
  have hw := hu.2 (nativeTestH10 Ω φ)
  have he := hp.2.trans (hw.trans (nativeTestH10_load_eq_integral Ω F φ))
  rw [Distribution.ofFun_apply hloc]
  simpa only [smul_eq_mul,mul_comm] using he

theorem nativeH1_matrix_source_distribution_eq_forcing
    (Ω : Opens E) (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (F : DerivLp n 2 (Ω : Set E)) (u : WkpSpaceOn n 1 2 (Ω : Set E))
    (hu : IsInteriorWeakDivergenceSolution A F u) (φ : 𝓓(Ω,ℝ)) :
    (Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤) (matrixTestOperator a ha Ω φ) =
        (Distribution.ofFun Ω (F : E → ℝ) (volume.restrict (Ω : Set E)) ⊤) φ := by
  have hloc : LocallyIntegrableOn (F : E → ℝ) Ω
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp F).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  rw [Distribution.ofFun_apply hloc]
  simpa only [smul_eq_mul,mul_comm] using
    nativeH1_matrix_source_distribution_action Ω A a ha hs hArep F u hu φ

end WeightedCalderon.DistributionRegularity
end
