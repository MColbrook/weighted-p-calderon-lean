module

public import MatrixSourceSmoothTest
public import DistributionL2Representative

/-! Actual test inclusion/globalization, genuine compactly supported native L2
source, and the EXACT norm identity with the original TauCeti testFunctionLp.
There is no source-norm comparison certificate: support and restricted-volume
norm identities are proved from actual representatives. AI-author Codex
Codex AI; Mathlib native test inclusion, Lp support/eLpNorm and the
pinned TauCeti test map retain their Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def enlargeNativeTest {O Ω : Opens E} (h : O ≤ Ω) (φ : 𝓓(O,ℝ)) : 𝓓(Ω,ℝ) :=
  ⟨(φ : E → ℝ),φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans h⟩

 theorem enlargeNativeTest_eq_monoCLM {O Ω : Opens E}
    (h : O ≤ Ω) (φ : 𝓓(O,ℝ)) :
    enlargeNativeTest h φ = (TestFunction.monoCLM ℝ φ : 𝓓(Ω,ℝ)) := by
  have he : ((TestFunction.monoCLM ℝ φ : 𝓓(Ω,ℝ)) : E → ℝ) = φ := by
    simp only [TestFunction.monoCLM_apply,le_rfl,h,and_self,if_true]
  ext x
  exact congrFun he.symm x

 def globalizeNativeTest {O : Opens E} (φ : 𝓓(O,ℝ)) : 𝓓((⊤ : Opens E),ℝ) :=
  enlargeNativeTest (show O ≤ ⊤ from le_top) φ

 theorem nativeCompactTestSource_norm (Ω : Set E)
    (φ : 𝓓((⊤ : Opens E),ℝ)) :
    ‖nativeCompactTestSource Ω φ‖ =
      (eLpNorm (φ : E → ℝ) 2 (SobolevSpace.domainMeasure n Ω)).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (nativeCompactTestSource_ae Ω φ)]

 theorem nativeCompactTestSource_norm_nativeTest (O Ω : Opens E)
    (h : O ≤ Ω) (φ : 𝓓(O,ℝ)) :
    ‖nativeCompactTestSource (Ω : Set E) (globalizeNativeTest φ)‖ =
      ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
  rw [nativeCompactTestSource_norm,TauCeti.norm_testFunctionLp]
  change (eLpNorm (φ : E → ℝ) 2 (volume.restrict (Ω : Set E))).toReal =
    (eLpNorm (φ : E → ℝ) 2 (volume.restrict (O : Set E))).toReal
  rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (φ.tsupport_subset.trans h)),
    eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans φ.tsupport_subset)]

 def compactNativeSource (Ω : Set E) (K : Compacts E)
    (φ : 𝓓((⊤ : Opens E),ℝ)) (hφK : tsupport (φ : E → ℝ) ⊆ (K : Set E)) :
    SourceBanach.supportedL2Subspace (SobolevSpace.domainMeasure n Ω) (K : Set E) := by
  refine ⟨nativeCompactTestSource Ω φ,?_⟩
  apply (SourceBanach.mem_supportedL2Subspace_iff
    (SobolevSpace.domainMeasure n Ω) K.isCompact.measurableSet _).2
  filter_upwards [nativeCompactTestSource_ae Ω φ] with x hx
  intro hxK
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun hs => hxK (hφK hs))


end WeightedCalderon.DistributionRegularity
end
