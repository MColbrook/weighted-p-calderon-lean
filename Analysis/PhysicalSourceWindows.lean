module

public import LocalGradientRestriction
public import SupportedL2Source

/-! True separated-window reciprocity for a physical Sobolev source
operator. The hypotheses here are its literal compact-test source
identity and symmetry of its actual L2 value map. These are discharged
by the constructed singular source operator in the source application;
no smooth kernel or reciprocity of local families is assumed.
Reuse: actual PDEAtlas graph restriction and Mathlib L2 inner product.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem sourceExtension_restricted_pairing
    (Ω U : Set (Space n)) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (F : DerivLp n 2 U) (u : H¹(Ω)) :
    (∫ y, sourceExtension Ω U hU F y * wkpBaseCoordinateCLM u y
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ y, F y * wkpBaseCoordinateCLM (restrictCLM hU hUΩ u) y
        ∂SobolevSpace.domainMeasure n U := by
  rw [sourceExtension_pairing Ω U hU hUΩ F]
  apply integral_congr_ae
  filter_upwards [restrictDerivLp_apply_ae hUΩ (wkpBaseCoordinateCLM u)] with y hy
  change F y * wkpBaseCoordinateCLM u y = F y * restrictDerivLp hUΩ (wkpBaseCoordinateCLM u) y
  rw [hy]

 theorem physical_source_window_reciprocity
    (Ω : Set (Space n)) (S : DerivLp n 2 Ω →L[ℝ] H¹(Ω))
    (hsym : ∀ F G : DerivLp n 2 Ω,
      ⟪wkpBaseCoordinateCLM (S F),G⟫_ℝ = ⟪F,wkpBaseCoordinateCLM (S G)⟫_ℝ)
    (U V : Set (Space n)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUΩ : U ⊆ Ω) (hVΩ : V ⊆ Ω)
    (F : DerivLp n 2 U) (G : DerivLp n 2 V) :
    (∫ y, G y * wkpBaseCoordinateCLM
      (restrictCLM hV hVΩ (S (sourceExtension Ω U hU F))) y
      ∂SobolevSpace.domainMeasure n V) =
      ∫ y, F y * wkpBaseCoordinateCLM
        (restrictCLM hU hUΩ (S (sourceExtension Ω V hV G))) y
        ∂SobolevSpace.domainMeasure n U := by
  rw [← sourceExtension_restricted_pairing Ω V hV hVΩ G,
    ← sourceExtension_restricted_pairing Ω U hU hUΩ F]
  have heq := hsym (sourceExtension Ω U hU F) (sourceExtension Ω V hV G)
  rw [L2.inner_def,L2.inner_def] at heq
  convert heq using 1 <;> apply integral_congr_ae <;> filter_upwards with y <;>
    simp only [RCLike.inner_apply,conj_trivial] <;> ring

 theorem physical_source_homogeneous_on_disjoint_window
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (S : DerivLp n 2 (Ω : Set (Space n)) →L[ℝ] H¹((Ω : Set (Space n))))
    (hsource : ∀ F : DerivLp n 2 (Ω : Set (Space n)), ∀ ψ : SmoothTest Ω,
      (∀ y ∈ tsupport (ψ : Space n → ℝ), a y ≠ 0) →
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (S F) y),
        gradient (ψ : Space n → ℝ) y⟫_ℝ ∂domainMeasure Ω) =
        ∫ y, F y * ψ y ∂domainMeasure Ω)
    (U V : Set (Space n)) (hU : IsOpen U) (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Space n))) (hUV : Disjoint U V)
    (hregular : ∀ y ∈ V, a y ≠ 0) (F : DerivLp n 2 U) :
    ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y)
        (wkpGradientCLM (restrictCLM hV.measurableSet hVΩ
          (S (sourceExtension Ω U hU.measurableSet F))) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0 := by
  let A := sourceExtension (Ω : Set (Space n)) U hU.measurableSet
  have hglobal (ψ : SmoothTest Ω) (hs : tsupport (ψ : Space n → ℝ) ⊆ V) :=
    hsource (A F) ψ (fun y hy => hregular y (hs hy))
  intro φ
  have hlocal := LinearizedLocal.tested_tensor_of_global_state Ω V hV hVΩ
    p γ a (A F) (S (A F)) hglobal φ
  rw [hlocal]
  apply integral_eq_zero_of_ae
  filter_upwards [restrictDerivLp_apply_ae hVΩ (A F),
    ae_mono (domainMeasure_le hVΩ)
      (sourceExtension_zero_outside Ω U hU.measurableSet F),
    ae_restrict_mem hV.measurableSet] with y hy hs hyV
  have hyU : y ∉ U := fun hyU => Set.disjoint_left.mp hUV hyU hyV
  rw [hy]
  change A F y * φ.1.toFun y = (0 : ℝ)
  rw [hs hyU,zero_mul]

end WeightedCalderon.GreenSource
end
