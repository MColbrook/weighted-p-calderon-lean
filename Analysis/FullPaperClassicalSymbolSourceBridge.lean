module
public import production_contract_full.ClassicalSymbolVocabulary
public import ClassicalSymbolSchwartzFubini
public import SmoothKernelSmoothingSymbol
/-! Exact ordinary classical-symbol, smoothing-seminorm and Fourier
interoperability. The full homogeneous sequence and every mixed remainder
are preserved. Codex AI; the actual pinned classical
calculus and attributed physical quantization formula are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open scoped ContDiff SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem classicalMixedJet_eq_source {m : ℕ} (j l : ℕ)
    (a : Space m → Space m → ℂ) (y ξ : Space m) :
    classicalMixedJet j l a y ξ=CalderonPaper.angularMixedJet j l a y ξ := rfl

def toNativeCompactClassicalSymbol {m : ℕ} {U K : Set (Space m)}
    {order : ℤ} {a : Space m → Space m → ℂ}
    (H : CompactClassicalSymbol U K order a) :
    CalderonPaper.CompactClassicalAngularSymbol U K order a :=
  ⟨H.smooth,H.cutoff,H.cutoffSmooth,H.cutoffZero,H.cutoffOne,H.coefficient,
    H.coefficientSmooth,H.homogeneous,H.remainder⟩

def ofNativeCompactClassicalSymbol {m : ℕ} {U K : Set (Space m)}
    {order : ℤ} {a : Space m → Space m → ℂ}
    (H : CalderonPaper.CompactClassicalAngularSymbol U K order a) :
    CompactClassicalSymbol U K order a :=
  ⟨H.smooth,H.cutoff,H.cutoffSmooth,H.cutoffZero,H.cutoffOne,H.coefficient,
    H.coefficientSmooth,H.homogeneous,H.remainder⟩

theorem toNative_ofNative_CompactClassicalSymbol {m : ℕ} {U K : Set (Space m)}
    {order : ℤ} {a : Space m → Space m → ℂ}
    (H : CalderonPaper.CompactClassicalAngularSymbol U K order a) :
    toNativeCompactClassicalSymbol (ofNativeCompactClassicalSymbol H)=H := by
  cases H
  rfl

theorem ofNative_toNative_CompactClassicalSymbol {m : ℕ} {U K : Set (Space m)}
    {order : ℤ} {a : Space m → Space m → ℂ}
    (H : CompactClassicalSymbol U K order a) :
    ofNativeCompactClassicalSymbol (toNativeCompactClassicalSymbol H)=H := by
  cases H
  rfl

theorem ofNative_CompactClassicalSymbol_coefficient {m : ℕ} {U K : Set (Space m)}
    {order : ℤ} {a : Space m → Space m → ℂ}
    (H : CalderonPaper.CompactClassicalAngularSymbol U K order a) :
    (ofNativeCompactClassicalSymbol H).coefficient=H.coefficient := rfl

theorem isSmoothingSymbol_iff_source {m : ℕ} (a : Space m × Space m → ℂ) :
    IsSmoothingSymbol a ↔ WeightedCalderon.OscillatoryKernel.IsSmoothingSymbol a := Iff.rfl

theorem symbolQuantization_eq_source {m : ℕ} (a : Space m → Space m → ℂ)
    (f : 𝓢(Space m,ℂ)) (y : Space m) :
    symbolQuantization a f y=WeightedCalderon.GreenSource.physicalSymbolQuantization a f y := rfl

end PalomarPaper
end
