module
public import NativeMatrixPointRemainder
public import NativeDistributionRestriction
import Mathlib.Tactic

/-! Literal local function reading of U - P + S(F). The original point source
is only represented on the displayed open observation set; no pole column L1
is inferred. The solve reading is justified by its actual AE H1 base identity.
New assembly: Codex AI; root's genuine distribution
restriction and Mathlib Apache-2.0 ofFun linearity are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open SobolevSpace.GraphSpace
open scoped ContDiff Topology ENNReal Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMatrixPointRemainder_local_reading
    (O Ω : Opens E) (hOΩ : O ≤ Ω) (U : 𝓓'(Ω,ℝ))
    (P : E → ℝ) (hP : LocallyIntegrableOn P (Ω : Set E))
    (u : WkpSpaceOn n 1 2 (Ω : Set E)) (G v : E → ℝ)
    (hG : LocallyIntegrableOn G (O : Set E))
    (hv : ContinuousOn v (O : Set E))
    (hRead : v =ᵐ[volume.restrict (O : Set E)] (wkpBaseCoordinateCLM u : E → ℝ))
    (hU : U.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O G (volume.restrict (O : Set E)) ⊤) :
    (nativeMatrixPointRemainder Ω U P u).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O (fun x => G x - P x + v x)
        (volume.restrict (O : Set E)) ⊤ := by
  have hPΩ : LocallyIntegrableOn P (Ω : Set E) (volume.restrict (Ω : Set E)) :=
    hP.mono_measure Measure.restrict_le_self
  have hBaseΩ : LocallyIntegrableOn (wkpBaseCoordinateCLM u : E → ℝ)
      (Ω : Set E) (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (wkpBaseCoordinateCLM u)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hPR := native_ofFun_restrict O Ω hOΩ P hPΩ
  have hBR := native_ofFun_restrict O Ω hOΩ (wkpBaseCoordinateCLM u : E → ℝ) hBaseΩ
  have hVR : Distribution.ofFun O (wkpBaseCoordinateCLM u : E → ℝ)
      (volume.restrict (O : Set E)) ⊤ =
      Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ := by
    exact Distribution.ofFun_congr_ae
      (Ω := O) (μ := volume.restrict (O : Set E)) (n := ⊤)
      (ae_restrict_of_ae hRead.symm)
  have hCompose :
      (nativeMatrixPointRemainder Ω U P u).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      U.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) -
      (Distribution.ofFun Ω P (volume.restrict (Ω : Set E)) ⊤).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) +
      (Distribution.ofFun Ω (wkpBaseCoordinateCLM u : E → ℝ)
        (volume.restrict (Ω : Set E)) ⊤).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) := by
    ext phi
    rfl
  rw [hCompose,hU,hPR,hBR,hVR]
  have hGl : LocallyIntegrableOn G (O : Set E) (volume.restrict (O : Set E)) :=
    hG.mono_measure Measure.restrict_le_self
  have hPl : LocallyIntegrableOn P (O : Set E) (volume.restrict (O : Set E)) :=
    (hP.mono_set hOΩ).mono_measure Measure.restrict_le_self
  have hvl : LocallyIntegrableOn v (O : Set E) (volume.restrict (O : Set E)) :=
    hv.locallyIntegrableOn O.isOpen.measurableSet
  have hFunction : (fun x => G x - P x + v x) = (G + -P) + v := by
    funext x
    simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
  rw [hFunction,Distribution.ofFun_add (hGl.add hPl.neg) hvl,
    Distribution.ofFun_add hGl hPl.neg,Distribution.ofFun_neg]
  simp only [sub_eq_add_neg]

end WeightedCalderon.DistributionRegularity
