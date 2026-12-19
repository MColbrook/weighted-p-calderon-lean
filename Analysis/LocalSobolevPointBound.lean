module

public import WholeVectorObservations
public import ContinuousInfinityBounds
public import PDE.Spaces.Sobolev.Extension.HigherOrder.Cutoff

/-! A proved point-evaluation estimate for genuine smooth representatives
of local Hm graphs. A fixed actual compact cutoff extends the graph to
whole space, where the proved Sobolev L-infinity observation is bounded.
No point-evaluation bound or representative convention is assumed.
Reuse: PDEAtlas cutoff extension/Sobolev embedding (Apache-2.0), Mathlib
Lp and continuous representative uniqueness. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

variable {n m : ℕ} [NeZero n]

 theorem contDiff_cutoff_product (V : Set (Space n)) (hV : IsOpen V)
    (χ f : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχV : tsupport χ ⊆ V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ V
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hV.mem_nhds hx))
  · have hxχ : x ∉ tsupport χ := fun hs => hx (hχV hs)
    have heq : (fun y => χ y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Space n => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq heq

 theorem exists_cutoff_point_bound
    (hm : (n : ℝ) < 2*(m : ℝ)) (V : Set (Space n)) (hV : IsOpen V)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space n)),ℝ))
    (hψ : tsupport ψ.toFun ⊆ V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : WkpSpaceOn n m 2 V) (f : Space n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f V →
      (wkpBaseCoordinateCLM U : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f →
      ∀ x : Space n, ψ x = 1 → ‖f x‖ ≤ B * ‖U‖ := by
  let L : WkpSpaceOn n m 2 V →L[ℝ] WkpSpaceOn n m 2 univ :=
    SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM hV isOpen_univ
      (subset_univ V) ψ hψ
  let J := Nonlinear.wholeScalarInfinityCLM (n := n) (m := m) hm
  refine ⟨‖J.comp L‖,by positivity,?_⟩
  intro U f hf hUf x hψx
  let g : Space n → ℝ := fun y => ψ y * f y
  have hg : Continuous g :=
    (contDiff_cutoff_product V hV ψ f ψ.contDiff hψ hf).continuous
  have hcut : (wkpBaseCoordinateCLM (L U) : Space n → ℝ) =ᵐ[volume]
      fun y => ψ y * wkpBaseCoordinateCLM U y := by
    change (wkpBaseCoordinateCLM
      (SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM hV isOpen_univ
        (subset_univ V) ψ hψ U) : Space n → ℝ) =ᵐ[volume] _
    rw [SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM_base]
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_univ] using!
      SobolevSpace.CompactSupportLocalization.cutoffExtendLp_apply_ae
        hV.measurableSet MeasurableSet.univ ψ (fun _ hy => hψ hy.1)
        (wkpBaseCoordinateCLM U)
  have hcond : ∀ᵐ y ∂volume, y ∈ V → wkpBaseCoordinateCLM U y = f y :=
    (ae_restrict_iff' hV.measurableSet).mp hUf
  have hrep : (J (L U) : Space n → ℝ) =ᵐ[volume] g := by
    filter_upwards [Nonlinear.wholeScalarInfinityCLM_ae hm (L U),hcut,hcond]
      with y hJ hL hU
    rw [hJ,hL]
    by_cases hy : y ∈ V
    · rw [hU hy]
    · have hzero : ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hy (hψ hs))
      simp only [g,hzero,zero_mul]
  have hgm : MemLp g ∞ volume := (memLp_congr_ae hrep).mp (Lp.memLp (J (L U)))
  have hnorm : ‖J (L U)‖ = lpNorm g ∞ volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae hrep]
    exact toReal_eLpNorm
  calc
    ‖f x‖ = ‖g x‖ := by simp only [g,hψx,one_mul]
    _ ≤ lpNorm g ∞ volume := Nonlinear.continuous_norm_le_lpNorm_top g hg hgm x
    _ = ‖J (L U)‖ := hnorm.symm
    _ ≤ ‖J.comp L‖ * ‖U‖ := (J.comp L).le_opNorm U

end WeightedCalderon.LinearizedLocal

end
