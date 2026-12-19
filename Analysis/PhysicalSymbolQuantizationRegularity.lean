module
public import LocalizedSchwartzQuantization
public import SourceExtension

/-! The genuine classical seminorms on EVERY compact subset imply actual
smoothness of the unlocalized pointwise Schwartz quantization on its true
open coordinate domain. Compact cutoffs and dominated differentiation
construct the local germs; no smooth-output certificate is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open scoped ContDiff SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physicalSymbolQuantization_contDiffOn
    {V : Set (X n)} {s : X n → X n → ℂ} (hV : IsOpen V)
    (hSymbol : ∀ Y : Set (X n),IsCompact Y → Y⊆V →
      Nonempty (CompactClassicalAngularSymbol V Y 1 s))
    (f : 𝓢(X n,ℂ)) :
    ContDiffOn ℝ ∞ (physicalSymbolQuantization s f) V := by
  intro p hp
  obtain ⟨m,U,hm,hmc,hmV,hU,hpU,_hUV,hOne,_hRange⟩ :=
    Extension.exists_cutoff_one_near_compact ({p}:Set (X n)) V
      isCompact_singleton hV (singleton_subset_iff.mpr hp)
  obtain ⟨H⟩ := hSymbol (tsupport m) hmc hmV
  have hS := localized_physicalSymbolQuantization_smooth hV m hm hmc hmV H f
  have he : physicalSymbolQuantization s f =ᶠ[nhds p]
      fun y : X n => (m y:ℂ)*physicalSymbolQuantization s f y := by
    filter_upwards [hU.mem_nhds (hpU (mem_singleton p))] with y hy
    rw [hOne hy,Complex.ofReal_one,one_mul]
  exact (hS.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

theorem physicalSymbolQuantization_frequency_integrableOn
    {V : Set (X n)} {s : X n → X n → ℂ} (hV : IsOpen V)
    (hSymbol : ∀ Y : Set (X n),IsCompact Y → Y⊆V →
      Nonempty (CompactClassicalAngularSymbol V Y 1 s))
    (f : 𝓢(X n,ℂ)) :
    ∀ y∈V,Integrable (fun ξ : X n =>
      Complex.exp (Complex.I*(inner ℝ ξ ((2*Real.pi) • y):ℂ))*
        s y ((2*Real.pi) • ξ)*(𝓕 f) ξ) := by
  intro y hy
  obtain ⟨H⟩ := hSymbol {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  exact classicalOrderOneSymbol_schwartz_quantization_integrable hV
    (singleton_subset_iff.mpr hy) H f y (mem_singleton y)

end WeightedCalderon.GreenSource
