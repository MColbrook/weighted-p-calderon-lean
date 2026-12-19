module
public import FullPaperWeakDNSourceBridge
public import OriginalBoundaryQuadraticValue
/-! The expanded canonical forward energy and quadratic value are the same
actual weak-solution/native-DN quantities, for every Sobolev datum and every
real affine parameter. Codex AI; uses proved weak existence,
geometric trace linearity, and the actual energy/weak-DN identity. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem forwardState_spec {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (gf : Space n → Space n) (hf : MemW1p D.carrier p f gf) :
    IsWeakSolution D.carrier p γ (forwardState D.carrier p γ f gf).1
      (forwardState D.carrier p γ f gf).2 ∧
    SameTrace D.carrier p (forwardState D.carrier p γ f gf).1 f
      (forwardState D.carrier p γ f gf).2 gf := by
  classical
  have hex : ∃ s : (Space n → ℝ) × (Space n → Space n),
      IsWeakSolution D.carrier p γ s.1 s.2 ∧ SameTrace D.carrier p s.1 f s.2 gf := by
    obtain ⟨u,g,hu,ht,_⟩ := weak_Dirichlet_wellposed D hn p hp γ hγ f gf hf
    exact ⟨(u,g),hu,ht⟩
  unfold forwardState
  rw [dif_pos hex]
  exact Classical.choose_spec hex

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem forwardEnergy_eq_nonlinearBoundaryEnergy
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (gf : Space (m+1) → Space (m+1))
    (hf : MemW1p D.carrier p f gf) (F : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hF : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p f gf).mp hf) =
        WeakProblem.boundaryValue (toSourceDomain D) F) :
    forwardEnergy D.carrier p γ f gf =
      WeakProblem.nonlinearBoundaryEnergy (toSourceDomain D) hn hp γ hγ F := by
  obtain ⟨hu,ht⟩ := forwardState_spec D hn p hp γ hγ f gf hf
  have huS := (weakSolution_iff_source D.carrier p γ _ _).mp hu
  have hfS := (memW1p_iff_source D.carrier p f gf).mp hf
  have htrace := ((WeakProblem.geometricTrace_eq_iff_sameTrace
    (toSourceDomain D) huS.2.1 hfS).mpr ht).trans hF
  have hDN := congrArg (fun (L : WeakProblem.BoundaryData (toSourceDomain D) p →L[ℝ] ℝ) => L F)
    (WeakProblem.nonlinearDN_eq_weakDN (toSourceDomain D) hn hp hγ huS F htrace)
  exact (WeakProblem.energy_from_weakDN (toSourceDomain D) hγ huS F htrace).2.trans
    (congrArg (fun z : ℝ => (1/p)*z) hDN.symm)

theorem forwardFluxPairing_eq_nonlinearDN
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (gf : Space (m+1) → Space (m+1))
    (hf : MemW1p D.carrier p f gf) (F : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hF : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p f gf).mp hf) =
        WeakProblem.boundaryValue (toSourceDomain D) F)
    (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1))
    (hMemH : MemW1p D.carrier p H hH)
    (Φ : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hΦ : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p H hH).mp hMemH) =
        WeakProblem.boundaryValue (toSourceDomain D) Φ) :
    forwardFluxPairing D.carrier p γ f gf H hH =
      WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ hγ F Φ := by
  obtain ⟨hu,ht⟩ := forwardState_spec D hn p hp γ hγ f gf hf
  have huS := (weakSolution_iff_source D.carrier p γ _ _).mp hu
  have hfS := (memW1p_iff_source D.carrier p f gf).mp hf
  have htrace := ((WeakProblem.geometricTrace_eq_iff_sameTrace
    (toSourceDomain D) huS.2.1 hfS).mpr ht).trans hF
  exact (WeakProblem.nonlinearDN_apply (toSourceDomain D) hn hp hγ huS F htrace Φ
    ((memW1p_iff_source D.carrier p H hH).mp hMemH) hΦ).symm

theorem reducedEnergyQuotient_eq_native
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (gf : Space (m+1) → Space (m+1))
    (hf : MemW1p D.carrier p f gf) (F : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hF : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p f gf).mp hf) =
        WeakProblem.boundaryValue (toSourceDomain D) F)
    (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1))
    (hMemH : MemW1p D.carrier p H hH)
    (Φ : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hΦ : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p H hH).mp hMemH) =
        WeakProblem.boundaryValue (toSourceDomain D) Φ) (t : ℝ) :
    reducedEnergyQuotient D.carrier p γ f gf H hH t =
      (2/t^2) * (WeakProblem.nonlinearBoundaryEnergy (toSourceDomain D) hn hp γ hγ (F+t • Φ) -
        WeakProblem.nonlinearBoundaryEnergy (toSourceDomain D) hn hp γ hγ F -
          t * WeakProblem.nonlinearDN (toSourceDomain D) hn hp γ hγ F Φ) := by
  let hfS := (memW1p_iff_source D.carrier p f gf).mp hf
  let hHS := (memW1p_iff_source D.carrier p H hH).mp hMemH
  have hAff := hfS.add (WeakProblem.scale_memW1p t hHS)
  have hAffTrace : WeakProblem.geometricTrace (toSourceDomain D) hAff =
      WeakProblem.boundaryValue (toSourceDomain D) (F+t • Φ) := by
    rw [WeakProblem.geometricTrace_add (toSourceDomain D) hfS
      (WeakProblem.scale_memW1p t hHS), WeakProblem.geometricTrace_scale (toSourceDomain D) t hHS,
      hF,hΦ,map_add,map_smul]
  have hAffP := (memW1p_iff_source D.carrier p _ _).mpr hAff
  unfold reducedEnergyQuotient reducedEnergy
  rw [forwardEnergy_eq_nonlinearBoundaryEnergy D hn hp γ hγ _ _ hAffP (F+t • Φ) hAffTrace,
    forwardEnergy_eq_nonlinearBoundaryEnergy D hn hp γ hγ f gf hf F hF,
    forwardFluxPairing_eq_nonlinearDN D hn hp γ hγ f gf hf F hF H hH hMemH Φ hΦ]

theorem quadraticBoundaryValue_eq_nonlinearBoundaryQuadraticValue
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (gf : Space (m+1) → Space (m+1))
    (hf : MemW1p D.carrier p f gf) (F : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hF : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p f gf).mp hf) =
        WeakProblem.boundaryValue (toSourceDomain D) F)
    (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1))
    (hMemH : MemW1p D.carrier p H hH)
    (Φ : WeakProblem.BoundaryData (toSourceDomain D) p)
    (hΦ : WeakProblem.geometricTrace (toSourceDomain D)
      ((memW1p_iff_source D.carrier p H hH).mp hMemH) =
        WeakProblem.boundaryValue (toSourceDomain D) Φ) :
    quadraticBoundaryValue D.carrier p γ f gf H hH =
      WeakProblem.nonlinearBoundaryQuadraticValue (toSourceDomain D) hn hp γ hγ F Φ := by
  unfold quadraticBoundaryValue WeakProblem.nonlinearBoundaryQuadraticValue
  apply congrArg (limUnder (𝓝[≠] (0 : ℝ)))
  funext t
  exact reducedEnergyQuotient_eq_native D hn hp γ hγ f gf hf F hF H hH hMemH Φ hΦ t

end PalomarPaper
end
