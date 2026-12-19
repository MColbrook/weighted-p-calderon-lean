module
public import BoundaryKernelAmbientExtension

/-! ONE actual compact ambient infinity extension of the localized
boundary field, now with actual zero support off the true cutoff product
and equality on the ENTIRE physical frontier product. This stronger
conclusion is proved from the explicit face-retraction construction,
not asserted for an arbitrary chosen extension. It makes the literal
localized DN kernel available to full boundary integrals without a false
outside-chart equality. Adapted from the accepted construction by Codex
Codex AI; attributed true chart/within-smoothness and
compact zero-germ proofs retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
 theorem actualBoundaryKernel_exists_supported_compact_smooth_extension
    (Ω : Set (Space n))
    (e f : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (i j : Fin n)
    (heside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x i)
    (hfside : ∀ x ∈ f.source,x ∈ Ω ↔ 0 < f x j)
    (K : Space n × Space n → ℝ)
    (hK : ContDiffOn ℝ ∞ K ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source)))
    (χ ρ : 𝓓((⊤ : Opens (Space n)),ℝ))
    (hχ : tsupport χ.toFun ⊆ actualBoundaryFaceWindow e i)
    (hρ : tsupport ρ.toFun ⊆ actualBoundaryFaceWindow f j) :
    ∃ H : Space n × Space n → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∀ z∉(tsupport χ.toFun ×ˢ tsupport ρ.toFun),H z=0) ∧
      ∀ x∈frontier Ω,∀ y∈frontier Ω,H (x,y)=χ x*ρ y*K (x,y) := by
  let H : Space n × Space n → ℝ := fun z =>
    χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z
  have hU : IsOpen (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j) :=
    (actualBoundaryFaceWindow_isOpen e he i).prod (actualBoundaryFaceWindow_isOpen f hf j)
  have hHs : ContDiffOn ℝ ∞ H
      (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j) :=
    ((χ.contDiff.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd)).contDiffOn.mul
      (actualBoundaryKernelRetraction_contDiffOn Ω e f he hei hf hfi i j heside hfside K hK)
  have hzero : ∀ z ∉ (tsupport χ.toFun ×ˢ tsupport ρ.toFun),H z=0 := by
    intro z hz
    by_cases hx : z.1 ∈ tsupport χ.toFun
    · have hy : z.2 ∉ tsupport ρ.toFun := fun hy => hz ⟨hx,hy⟩
      have hy0 : ρ z.2=0 := image_eq_zero_of_notMem_tsupport hy
      change χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z=0
      rw [hy0,mul_zero,zero_mul]
    · have hx0 : χ z.1=0 := image_eq_zero_of_notMem_tsupport hx
      change χ z.1*ρ z.2*actualBoundaryKernelRetraction e f i j K z=0
      rw [hx0,zero_mul,zero_mul]
  have hsm := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    (actualBoundaryFaceWindow e i ×ˢ actualBoundaryFaceWindow f j)
    (tsupport χ.toFun ×ˢ tsupport ρ.toFun) hU
    (χ.hasCompactSupport.prod ρ.hasCompactSupport)
    (fun z hz => ⟨hχ hz.1,hρ hz.2⟩) H hHs hzero
  refine ⟨H,hsm.1,hsm.2,hzero,?_⟩
  intro x hx y hy
  by_cases hxe : x∈e.source
  · by_cases hyf : y∈f.source
    · have heq : actualBoundaryKernelRetraction e f i j K (x,y)=K (x,y) :=
        actualBoundaryKernelRetraction_eq_on_frontier Ω e f he hf i j heside hfside K
          (show (x,y)∈(frontier Ω∩e.source) ×ˢ (frontier Ω∩f.source) from ⟨⟨hx,hxe⟩,⟨hy,hyf⟩⟩)
      exact congrArg (fun v : ℝ => χ x*ρ y*v) heq
    · have hyρ : y∉tsupport ρ.toFun := fun hs => hyf (hρ hs).1
      have hρ0 : ρ y=0 := image_eq_zero_of_notMem_tsupport hyρ
      rw [hzero _ (fun hz => hyρ hz.2),hρ0,mul_zero,zero_mul]
  · have hxχ : x∉tsupport χ.toFun := fun hs => hxe (hχ hs).1
    have hχ0 : χ x=0 := image_eq_zero_of_notMem_tsupport hxχ
    rw [hzero _ (fun hz => hxχ hz.1),hχ0,zero_mul,zero_mul]

end WeightedCalderon.GreenSource
