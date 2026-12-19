module
public import FullPaperWeakDNSourceBridge

/-! Convert equality of the genuine weak DN functionals on a common full
Sobolev trace to the paper's expanded full nonlinear-DN statement.
This bridge does not use weak Dirichlet existence or a dimension restriction.
Author: Codex AI, using the attributed genuine trace,
weak-flux and source-vocabulary bridges in the imported modules. -/

@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory
open scoped ENNReal Topology InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sameNonlinearDN_of_weakDN_equality_on_common_trace
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (D : WeakProblem.SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (γ₁ γ₂ : Space (m+1) → ℝ)
    (hγ₁ : WeakProblem.SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : WeakProblem.SmoothPositiveWeight D.carrier γ₂)
    (hCommon : ∀ (u₁ : Space (m+1) → ℝ) (g₁ : Space (m+1) → Space (m+1))
      (hu₁ : WeakProblem.IsWeakSolution D.carrier p γ₁ u₁ g₁)
      (u₂ : Space (m+1) → ℝ) (g₂ : Space (m+1) → Space (m+1))
      (hu₂ : WeakProblem.IsWeakSolution D.carrier p γ₂ u₂ g₂),
      WeakProblem.geometricTrace D hu₁.2.1 = WeakProblem.geometricTrace D hu₂.2.1 →
      WeakProblem.weakDN D hγ₁ hu₁ = WeakProblem.weakDN D hγ₂ hu₂) :
    SameNonlinearDN D.carrier p γ₁ γ₂ := by
  intro f gf hf u₁ g₁ u₂ g₂ hu₁ ht₁ hu₂ ht₂ H hH hMemH
  have hfS := (memW1p_iff_source D.carrier p f gf).mp hf
  have hHS := (memW1p_iff_source D.carrier p H hH).mp hMemH
  have hu₁S := (weakSolution_iff_source D.carrier p γ₁ u₁ g₁).mp hu₁
  have hu₂S := (weakSolution_iff_source D.carrier p γ₂ u₂ g₂).mp hu₂
  have ht₁S := (sameTrace_iff_source D.carrier p u₁ f g₁ gf).mp ht₁
  have ht₂S := (sameTrace_iff_source D.carrier p u₂ f g₂ gf).mp ht₂
  have hTrace :=
    ((WeakProblem.geometricTrace_eq_iff_sameTrace D hu₁S.2.1 hfS).mpr ht₁S).trans
      ((WeakProblem.geometricTrace_eq_iff_sameTrace D hu₂S.2.1 hfS).mpr ht₂S).symm
  have hDN := hCommon u₁ g₁ hu₁S u₂ g₂ hu₂S hTrace
  obtain ⟨Φ,hΦ⟩ := exists_geometricDatum_of_sourceMemW1p D hp hHS
  refine ⟨?_,?_,?_⟩
  · exact WeakProblem.fluxPairDensity_integrable D.carrier p
      (WeakProblem.coefficientBound D hγ₁) hp
      (WeakProblem.coefficientBound_nonneg D hγ₁) γ₁ g₁ hH
      hγ₁.aestronglyMeasurable (WeakProblem.coefficientBound_abs D hγ₁)
      hu₁S.2.1.gradient_memLp hHS.gradient_memLp
  · exact WeakProblem.fluxPairDensity_integrable D.carrier p
      (WeakProblem.coefficientBound D hγ₂) hp
      (WeakProblem.coefficientBound_nonneg D hγ₂) γ₂ g₂ hH
      hγ₂.aestronglyMeasurable (WeakProblem.coefficientBound_abs D hγ₂)
      hu₂S.2.1.gradient_memLp hHS.gradient_memLp
  · calc
      dnPairing D.carrier p γ₁ g₁ hH = WeakProblem.weakDN D hγ₁ hu₁S Φ :=
        (WeakProblem.weakDN_extension_independent D hγ₁ hu₁S Φ hHS hΦ).symm
      _ = WeakProblem.weakDN D hγ₂ hu₂S Φ :=
        congrArg (fun L => L Φ) hDN
      _ = dnPairing D.carrier p γ₂ g₂ hH :=
        WeakProblem.weakDN_extension_independent D hγ₂ hu₂S Φ hHS hΦ

end PalomarPaper
end
