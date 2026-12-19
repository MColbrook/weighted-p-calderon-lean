module

public import NativeTensorTests
public import LocalNativeTestMultiplier

/-! Actual native LF multiplication on a PRODUCT open domain by a coefficient
smooth only in the first variable. Compact-stage extensions are constructed on
the actual projected compact support, then pulled back by fst. Mathlib limitCLM
proves continuity. No product multiplier or continuity certificate is supplied.
Codex AI, adapting the actual LF construction of Codex AI.
Native tensor tests and Mathlib LF/bilinear calculus retain their attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace Filter
open scoped ENNReal ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => E × E

def firstVariableTestProduct
    (S U : Opens E) (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (φ : 𝓓(nativeProductDomain S U,ℝ)) :
    𝓓(nativeProductDomain S U,ℝ) := by
  have hc : ContDiff ℝ ∞ (fun z : P => φ z*w z.1) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ (nativeProductDomain S U : Set P)
    · exact φ.contDiff.contDiffAt.mul
        ((hw.contDiffAt (S.isOpen.mem_nhds hz.1)).comp z contDiff_fst.contDiffAt)
    · have hnot : z ∉ tsupport (φ : P → ℝ) :=
        fun h => hz (φ.tsupport_subset h)
      have he : (fun y : P => φ y*w y.1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (φ : P → ℝ)).isOpen_compl.mem_nhds hnot]
          with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : P => (0 : ℝ)) z)
        |>.congr_of_eventuallyEq he
  exact ⟨fun z => φ z*w z.1,hc,φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans φ.tsupport_subset⟩

def firstVariableTestMultiplier
    (hn : 0 < n) (S U : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E)) :
    𝓓(nativeProductDomain S U,ℝ) →L[ℝ] 𝓓(nativeProductDomain S U,ℝ) := by
  let L (K : Compacts P) : Compacts E :=
    ⟨Prod.fst '' (K : Set P),K.isCompact.image continuous_fst⟩
  have hLS (K : Compacts P)
      (hKS : (K : Set P) ⊆ (nativeProductDomain S U : Set P)) :
      (L K : Set E) ⊆ (S : Set E) := by
    rintro x ⟨z,hz,rfl⟩
    exact (hKS hz).1
  let c (K : Compacts P)
      (hKS : (K : Set P) ⊆ (nativeProductDomain S U : Set P)) : E → ℝ :=
    Classical.choose (exists_global_smooth_scalar_germ hn S (L K) (hLS K hKS) w hw)
  have hc (K : Compacts P)
      (hKS : (K : Set P) ⊆ (nativeProductDomain S U : Set P)) :
      ContDiff ℝ ∞ (c K hKS) ∧ ∀ x ∈ (L K : Set E), c K hKS =ᶠ[𝓝 x] w :=
    Classical.choose_spec (exists_global_smooth_scalar_germ hn S (L K) (hLS K hKS) w hw)
  refine TestFunction.limitCLM ℝ (firstVariableTestProduct S U w hw)
    (fun K hKS => (TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hc K hKS).1.comp contDiff_fst)).comp
        (TestFunction.ofSupportedInCLM ℝ hKS)) ?_
  intro K hKS φ
  ext z
  change φ z*w z.1 = φ z*c K hKS z.1
  by_cases hz : z ∈ (K : Set P)
  · rw [((hc K hKS).2 z.1 ⟨z,hz,rfl⟩).eq_of_nhds]
  · have hzero : φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
    rw [hzero,zero_mul,zero_mul]

theorem firstVariableTestMultiplier_apply
    (hn : 0 < n) (S U : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (φ : 𝓓(nativeProductDomain S U,ℝ)) (z : P) :
    firstVariableTestMultiplier hn S U w hw φ z = φ z*w z.1 := by rfl

theorem firstVariableTestMultiplier_tensor
    (hn : 0 < n) (S U : Opens E) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E)) (φ : 𝓓(S,ℝ)) (f : 𝓓(U,ℝ)) :
    firstVariableTestMultiplier hn S U w hw (nativeTensorTest S U φ f) =
      nativeTensorTest S U (localNativeTestMultiplier hn S w hw φ) f := by
  ext z
  change (φ z.1*f z.2)*w z.1 = (φ z.1*w z.1)*f z.2
  ring

end WeightedCalderon.DistributionRegularity
end
