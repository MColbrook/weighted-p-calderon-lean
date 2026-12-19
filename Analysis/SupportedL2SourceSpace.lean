module

public import PDE.Analysis.MeasureTheory.Lp.Restriction
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The genuine Banach subspace of scalar L2 sources supported almost everywhere
in a measurable set. It is the kernel of actual restriction to the complement;
closedness, completeness and the literal representative support law are proved.
Reuse: PDEAtlas restrictionCLMOfLE, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258; Mathlib Lp extensionality and closed
continuous-linear kernels at 56a005855ea17e0b0958f73ec801ae140b0a1679.
New assembly: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SourceBanach

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

def supportedL2Subspace (μ : Measure X) (K : Set X) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  (Lp.restrictionCLMOfLE (E := ℝ) (p := 2)
    (μ := μ.restrict Kᶜ) (ν := μ) Measure.restrict_le_self).ker

theorem supportedL2Subspace_isClosed (μ : Measure X) (K : Set X) :
    IsClosed (supportedL2Subspace μ K : Set (Lp ℝ 2 μ)) :=
  (Lp.restrictionCLMOfLE (E := ℝ) (p := 2)
    (μ := μ.restrict Kᶜ) (ν := μ) Measure.restrict_le_self).isClosed_ker

instance supportedL2Subspace_completeSpace (μ : Measure X) (K : Set X) :
    CompleteSpace (supportedL2Subspace μ K) :=
  (supportedL2Subspace_isClosed μ K).completeSpace_coe

theorem mem_supportedL2Subspace_iff (μ : Measure X) {K : Set X}
    (hK : MeasurableSet K) (f : Lp ℝ 2 μ) :
    f ∈ supportedL2Subspace μ K ↔ ∀ᵐ x ∂μ, x ∉ K → f x = 0 := by
  let A := Lp.restrictionCLMOfLE (E := ℝ) (p := 2)
    (μ := μ.restrict Kᶜ) (ν := μ) Measure.restrict_le_self
  have hA := Lp.restrictionCLMOfLE_apply_ae (E := ℝ) (p := 2)
    (μ := μ.restrict Kᶜ) (ν := μ) Measure.restrict_le_self f
  change A f = 0 ↔ _
  constructor
  · intro hf
    have hz : (A f : X → ℝ) =ᵐ[μ.restrict Kᶜ] (0 : X → ℝ) := by
      rw [hf]
      exact Lp.coeFn_zero ℝ 2 (μ.restrict Kᶜ)
    exact (ae_restrict_iff' hK.compl).mp (hA.symm.trans hz)
  · intro hf
    have hz : (f : X → ℝ) =ᵐ[μ.restrict Kᶜ] (0 : X → ℝ) :=
      (ae_restrict_iff' hK.compl).mpr hf
    apply Lp.ext
    exact hA.trans (hz.trans (Lp.coeFn_zero ℝ 2 (μ.restrict Kᶜ)).symm)

theorem supportedL2Subspace_support (μ : Measure X) {K : Set X}
    (hK : MeasurableSet K) (F : supportedL2Subspace μ K) :
    ∀ᵐ x ∂μ, x ∉ K → (F : Lp ℝ 2 μ) x = 0 :=
  (mem_supportedL2Subspace_iff μ hK F.val).mp F.property

end WeightedCalderon.SourceBanach
