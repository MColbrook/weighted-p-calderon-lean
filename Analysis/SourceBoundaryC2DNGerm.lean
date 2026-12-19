module
public import SourceBoundaryC2Holder
import Mathlib.Tactic
/-! Source-only literal C2,alpha boundary DN germs and original smooth
variations. The full big-Holder space is constructed from the actual smooth
domain; its atlas-independent topology is proved by actual norm comparisons.
Equality is in the ENTIRE true fractional-trace dual, for every datum of the
open neighbourhood. Every smooth real boundary direction is covered by the
proved compact ambient realization, and the native argument is exactly the
original smooth datum of f0+t H. No line-continuity, lifting or topology
certificate is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory SobolevSpace
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem source_C2_DN_germ_original_smooth_affine_line
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U : Set (SourceBoundaryC2Holder D α)) (hU : IsOpen U)
    (hf : sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0 ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (sourceBoundaryC2NativeDatum D hp α v)=
        nonlinearDN D hn hp γ2 hγ2 (sourceBoundaryC2NativeDatum D hp α v))
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) :
    ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t)))=
      nonlinearDN D hn hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t))) := by
  have hLine := actual_C2_DN_germ_affine_line
    (A := sourceBoundarySmoothAtlas D) D hn hp (source_boundary_atlas_forward_smooth D)
    γ1 γ2 hγ1 hγ2
    (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0)
    (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 H hH) U hU hf hDN
  filter_upwards [hLine] with t ht
  change nonlinearDN D hn hp γ1 hγ1
    (sourceBoundaryC2NativeDatum D hp α (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0)+
      t • sourceBoundaryC2NativeDatum D hp α (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 H hH))=
    nonlinearDN D hn hp γ2 hγ2
    (sourceBoundaryC2NativeDatum D hp α (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0)+
      t • sourceBoundaryC2NativeDatum D hp α (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 H hH)) at ht
  rw [original_smooth_boundary_datum_affine D hp f0 H hf0 hH t]
  simpa only [sourceBoundaryC2NativeDatum_of_smoothAmbient] using ht

theorem source_C2_DN_germ_every_original_smooth_boundary_direction
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U : Set (SourceBoundaryC2Holder D α)) (hU : IsOpen U)
    (hf : sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0 ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (sourceBoundaryC2NativeDatum D hp α v)=
        nonlinearDN D hn hp γ2 hγ2 (sourceBoundaryC2NativeDatum D hp α v))
    (h : frontier (D.carrier : Set X) → ℝ) (hh : SourceSmoothBoundaryFunction D h) :
    ∃ H : X → ℝ, ∃ hH : ContDiff ℝ ∞ H, HasCompactSupport H ∧
      (∀ P : frontier (D.carrier : Set X),H P=h P) ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        nonlinearDN D hn hp γ1 hγ1
          (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t)))=
        nonlinearDN D hn hp γ2 hγ2
          (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t))) := by
  obtain ⟨H,hH,hHc,hRead⟩ := (source_smooth_boundary_iff_compact_ambient D h).mp hh
  exact ⟨H,hH,hHc,hRead,source_C2_DN_germ_original_smooth_affine_line
    D hn hp γ1 γ2 hγ1 hγ2 α hα0 hα1 f0 hf0 U hU hf hDN H hH⟩

theorem source_C2_DN_germ_original_smooth_boundary_energy
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U : Set (SourceBoundaryC2Holder D α)) (hU : IsOpen U)
    (hf : sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0 ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (sourceBoundaryC2NativeDatum D hp α v)=
        nonlinearDN D hn hp γ2 hγ2 (sourceBoundaryC2NativeDatum D hp α v))
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) :
    ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearBoundaryEnergy D hn hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t)))=
      nonlinearBoundaryEnergy D hn hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp (f0+t • H) (hf0.add (hH.const_smul t))) := by
  filter_upwards [source_C2_DN_germ_original_smooth_affine_line
    D hn hp γ1 γ2 hγ1 hγ2 α hα0 hα1 f0 hf0 U hU hf hDN H hH] with t ht
  unfold nonlinearBoundaryEnergy
  rw [ht]

end WeightedCalderon.WeakProblem
