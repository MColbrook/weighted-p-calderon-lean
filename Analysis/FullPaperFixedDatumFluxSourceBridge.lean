module
public import FullPaperForwardEnergySourceBridge
/-! At one full Sobolev datum, equality of every actual weak flux pairing is
exactly equality of the genuine native DN functional at its actual geometric
trace. No smoothness restriction is placed on the test datum.
Codex AI, reusing checked geometric trace and weak DN proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem sameFluxAtOneDatum_iff_geometric_nonlinearDN_eq_at
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ₁ γ₂ : Space (m+1) → ℝ)
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (f : Space (m+1) → ℝ) (gf : Space (m+1) → Space (m+1))
    (hf : MemW1p D.carrier p f gf) (F : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hF : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p f gf).mp hf) =
        WeakProblem.boundaryValue (toSourceDomain D) F) :
    SameFluxAtOneDatum D.carrier p γ₁ γ₂ f gf ↔
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₁ hγ₁ F =
        WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₂ hγ₂ F := by
  have hγ₁s : WeakProblem.SmoothPositiveWeight (toSourceDomain D).carrier γ₁ := hγ₁
  have hγ₂s : WeakProblem.SmoothPositiveWeight (toSourceDomain D).carrier γ₂ := hγ₂
  constructor
  · intro hFlux
    apply ContinuousLinearMap.ext
    intro Φ
    let T := WeakProblem.boundaryLifting (toSourceDomain D) hp Φ
    have hT := WeakProblem.atlasSobolev_memW1p T
    have hTP := (memW1p_iff_source D.carrier p _ _).mpr hT
    have hTtrace := WeakProblem.geometricTrace_boundaryLifting (toSourceDomain D) hp Φ
    obtain ⟨hu₁,ht₁⟩ := forwardState_spec D hn p hp γ₁ hγ₁ f gf hf
    obtain ⟨hu₂,ht₂⟩ := forwardState_spec D hn p hp γ₂ hγ₂ f gf hf
    have heq := (hFlux
      (forwardState D.carrier p γ₁ f gf).1 (forwardState D.carrier p γ₁ f gf).2
      (forwardState D.carrier p γ₂ f gf).1 (forwardState D.carrier p γ₂ f gf).2
      hu₁ ht₁ hu₂ ht₂ (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) hTP).2.2
    calc
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₁ hγ₁ F Φ =
          forwardFluxPairing D.carrier p γ₁ f gf
            (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) :=
        (forwardFluxPairing_eq_nonlinearDN D hn hp γ₁ hγ₁ f gf hf F hF
          (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) hTP Φ hTtrace).symm
      _ = forwardFluxPairing D.carrier p γ₂ f gf
            (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) := heq
      _ = WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₂ hγ₂ F Φ :=
        forwardFluxPairing_eq_nonlinearDN D hn hp γ₂ hγ₂ f gf hf F hF
          (WeakProblem.atlasValue T) (WeakProblem.atlasGradient T) hTP Φ hTtrace
  · intro hMap u₁ g₁ u₂ g₂ hu₁ ht₁ hu₂ ht₂ H hH hMemH
    have hfS := (memW1p_iff_source D.carrier p f gf).mp hf
    have hHS := (memW1p_iff_source D.carrier p H hH).mp hMemH
    have hu₁S := (weakSolution_iff_source D.carrier p γ₁ u₁ g₁).mp hu₁
    have hu₂S := (weakSolution_iff_source D.carrier p γ₂ u₂ g₂).mp hu₂
    have hTrace₁ := ((WeakProblem.geometricTrace_eq_iff_sameTrace
      (toSourceDomain D) hu₁S.2.1 hfS).mpr ht₁).trans hF
    have hTrace₂ := ((WeakProblem.geometricTrace_eq_iff_sameTrace
      (toSourceDomain D) hu₂S.2.1 hfS).mpr ht₂).trans hF
    obtain ⟨Φ,hΦ⟩ := exists_geometricDatum_of_sourceMemW1p (toSourceDomain D) hp hHS
    refine ⟨?_,?_,?_⟩
    · exact WeakProblem.fluxPairDensity_integrable (toSourceDomain D).carrier p
        (WeakProblem.coefficientBound (toSourceDomain D) hγ₁s) hp
        (WeakProblem.coefficientBound_nonneg (toSourceDomain D) hγ₁s) γ₁ g₁ hH
        hγ₁s.aestronglyMeasurable (WeakProblem.coefficientBound_abs (toSourceDomain D) hγ₁s)
        hu₁S.2.1.gradient_memLp hHS.gradient_memLp
    · exact WeakProblem.fluxPairDensity_integrable (toSourceDomain D).carrier p
        (WeakProblem.coefficientBound (toSourceDomain D) hγ₂s) hp
        (WeakProblem.coefficientBound_nonneg (toSourceDomain D) hγ₂s) γ₂ g₂ hH
        hγ₂s.aestronglyMeasurable (WeakProblem.coefficientBound_abs (toSourceDomain D) hγ₂s)
        hu₂S.2.1.gradient_memLp hHS.gradient_memLp
    · calc
        dnPairing D.carrier p γ₁ g₁ hH =
            WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₁ hγ₁ F Φ :=
          (WeakProblem.nonlinearDN_apply (toSourceDomain D) hn hp hγ₁s hu₁S F hTrace₁
            Φ hHS hΦ).symm
        _ = WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ₂ hγ₂ F Φ :=
          congrArg (fun L => L Φ) hMap
        _ = dnPairing D.carrier p γ₂ g₂ hH :=
          WeakProblem.nonlinearDN_apply (toSourceDomain D) hn hp hγ₂s hu₂S F hTrace₂ Φ hHS hΦ

end PalomarPaper
end
