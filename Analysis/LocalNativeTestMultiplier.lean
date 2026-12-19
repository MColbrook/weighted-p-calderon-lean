module

public import SmoothSymmetricMatrixLocalization
public import NativeCompactTestSource

/-! Genuine continuous LF multiplication of native tests by a scalar smooth
ONLY on the open test domain. A compact-stage smooth germ extension is actually
constructed; Mathlib's LF universal property proves continuity. No globally
smooth extension or multiplier-continuity certificate is an input.
AI-author Codex AI; Mathlib TestFunction.limitCLM and
bilinLeftCLM, plus the proved compact plateau/germ extension, are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_global_smooth_scalar_germ
    (hn : 0 < n) (S : Opens E) (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) :
    ∃ c : E → ℝ, ContDiff ℝ ∞ c ∧ ∀ x ∈ (K : Set E), c =ᶠ[𝓝 x] w := by
  obtain ⟨b,hb,_,hbg⟩ := exists_global_smooth_symmetric_matrix_germ
    (S : Set E) (K : Set E) S.isOpen K.isCompact hKS
    (fun _ _ => w) (fun _ _ => hw) (fun _ _ _ _ => rfl)
  let i : Fin n := ⟨0,hn⟩
  exact ⟨b i i,hb i i,fun x hx => hbg x hx i i⟩

def localNativeTestProduct
    (S : Opens E) (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (φ : 𝓓(S,ℝ)) : 𝓓(S,ℝ) := by
  have hc : ContDiff ℝ ∞ (fun x => φ x*w x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ (S : Set E)
    · exact φ.contDiff.contDiffAt.mul (hw.contDiffAt (S.isOpen.mem_nhds hx))
    · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h => hx (φ.tsupport_subset h)
      have he : (fun y => φ y*w y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds hnot]
          with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x)
        |>.congr_of_eventuallyEq he
  exact ⟨fun x => φ x*w x,hc,φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans φ.tsupport_subset⟩

theorem localNativeTestProduct_apply
    (S : Opens E) (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (φ : 𝓓(S,ℝ)) (x : E) : localNativeTestProduct S w hw φ x = φ x*w x := rfl

def localNativeTestMultiplier
    (hn : 0 < n) (S : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E)) : 𝓓(S,ℝ) →L[ℝ] 𝓓(S,ℝ) := by
  let c (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E)) : E → ℝ :=
    Classical.choose (exists_global_smooth_scalar_germ hn S K hKS w hw)
  have hc (K : Compacts E) (hKS : (K : Set E) ⊆ (S : Set E)) :
      ContDiff ℝ ∞ (c K hKS) ∧ ∀ x ∈ (K : Set E), c K hKS =ᶠ[𝓝 x] w :=
    Classical.choose_spec (exists_global_smooth_scalar_germ hn S K hKS w hw)
  refine TestFunction.limitCLM ℝ (localNativeTestProduct S w hw)
    (fun K hKS => (TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
      (hc K hKS).1).comp (TestFunction.ofSupportedInCLM ℝ hKS)) ?_
  intro K hKS φ
  ext x
  change φ x*w x = φ x*c K hKS x
  by_cases hx : x ∈ (K : Set E)
  · rw [((hc K hKS).2 x hx).eq_of_nhds]
  · have hzero : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    rw [hzero,zero_mul,zero_mul]

theorem localNativeTestMultiplier_apply
    (hn : 0 < n) (S : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E)) (φ : 𝓓(S,ℝ)) (x : E) :
    localNativeTestMultiplier hn S w hw φ x = φ x*w x := by rfl

theorem localNativeTestMultiplier_restrict
    (hn : 0 < n) (O S : Opens E) (hOS : O ≤ S)
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E)) (φ : 𝓓(O,ℝ)) :
    localNativeTestMultiplier hn S w hw (enlargeNativeTest hOS φ) =
      enlargeNativeTest hOS (localNativeTestMultiplier hn O w (hw.mono hOS) φ) := by
  ext x
  rfl

end WeightedCalderon.DistributionRegularity
end
