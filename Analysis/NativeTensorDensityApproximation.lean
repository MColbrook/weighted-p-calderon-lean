module

public import CompactParameterSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! A genuine two-variable approximate identity for native tensor extensionality. The partial scalar mollification is globally smooth by an actual compact parameter integral. The double mollification tends to the original value by TWO actual normalized-bump approximation theorems, including the required joint parameter convergence. No tensor density, distribution extensionality or derivative-convergence premise is assumed. Codex AI; Mathlib Apache-2.0 convolution and actual compact smooth integral calculus are reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem native_tensor_density_partial_mollification_contDiff
    (P : E × F → ℝ) (hP : ContDiff ℝ ∞ P) (ψ : ContDiffBump (0 : F)) :
    ContDiff ℝ ∞ (fun s : E => ∫ t : F, ψ.normed volume t * P (s,-t)) := by
  let K : Set F := tsupport (ψ.normed volume)
  let H : E × F → ℝ := fun z => ψ.normed volume z.2 * P (z.1,-z.2)
  have hH : ContDiff ℝ ∞ H :=
    ((ψ.contDiff_normed (μ := (volume : Measure F))).comp contDiff_snd).mul
      (hP.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hc := WeightedCalderon.Parametric.contDiff_compactIntegral H hH K
    (ψ.hasCompactSupport_normed (μ := (volume : Measure F)))
  have heq (s : E) : (∫ t in K, H (s,t)) = ∫ t, H (s,t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      change ψ.normed volume t * P (s,-t) = 0
      rw [image_eq_zero_of_notMem_tsupport ht,zero_mul])
  simpa only [heq,H] using hc

theorem native_tensor_density_double_mollification_tendsto
    (P : E × F → ℝ) (hP : ContDiff ℝ ∞ P)
    (φ : ℕ → ContDiffBump (0 : E)) (ψ : ℕ → ContDiffBump (0 : F))
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 (0 : ℝ)))
    (hψ : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun k => ∫ s : E, (φ k).normed volume s *
      (∫ t : F, (ψ k).normed volume t * P (-s,-t))) atTop (𝓝 (P (0,0))) := by
  have hψprod : Tendsto (fun z : ℕ × E => (ψ z.1).rOut)
      (atTop ×ˢ 𝓝 (0 : E)) (𝓝 (0 : ℝ)) := hψ.comp tendsto_fst
  have hp : Tendsto (fun z : (ℕ × E) × F => (z.1.2,z.2))
      ((atTop ×ˢ 𝓝 (0 : E)) ×ˢ 𝓝 (0 : F)) (𝓝 ((0 : E),(0 : F))) :=
    (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hjoint : Tendsto (fun z : (ℕ × E) × F => P (z.1.2,z.2))
      ((atTop ×ˢ 𝓝 (0 : E)) ×ˢ 𝓝 (0 : F)) (𝓝 (P (0,0))) :=
    (hP.continuous.tendsto (0,0)).comp hp
  have hInner := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure F))
    (φ := fun z : ℕ × E => ψ z.1) (g := fun z t => P (z.2,t))
    (k := fun _ => (0 : F)) (x₀ := (0 : F)) (z₀ := P (0,0)) hψprod
    (Eventually.of_forall fun z =>
      (hP.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hjoint tendsto_const_nhds
  have hR : ∀ k, AEStronglyMeasurable
      (fun s : E => ∫ t : F, (ψ k).normed volume t * P (s,-t)) volume :=
    fun k => (native_tensor_density_partial_mollification_contDiff P hP (ψ k)).continuous.aestronglyMeasurable
  have hOuter := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure E))
    (φ := φ) (g := fun k s => ∫ t : F, (ψ k).normed volume t * P (s,-t))
    (k := fun _ => (0 : E)) (x₀ := (0 : E)) (z₀ := P (0,0)) hφ
    (Eventually.of_forall hR)
    (by
      have heq : Function.uncurry
          (fun (k : ℕ) (s : E) => ∫ t : F, (ψ k).normed volume t * P (s,-t)) =
          (fun z : ℕ × E => ∫ t : F, (ψ z.1).normed volume t * P (z.2,-t)) := by
        funext z
        obtain ⟨k,s⟩ := z
        rfl
      rw [heq]
      simpa only [convolution_def,lsmul_apply,smul_eq_mul,zero_sub] using hInner)
    tendsto_const_nhds
  simpa only [convolution_def,lsmul_apply,smul_eq_mul,zero_sub] using hOuter

end WeightedCalderon.DistributionRegularity
end
