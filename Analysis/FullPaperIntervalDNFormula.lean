module
public import production_contract_interval.StatementVocabulary
public import ActualIntervalNonlinearDN
/-! Full original interval weak DN formula, without any supplied forward state.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon WeightedCalderon.OneDimensional
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem intervalOpens_eq_source (a b : ℝ) (hab : a<b) :
    intervalOpens a b=(intervalDomain a b hab).carrier := by
  ext x
  exact (mem_intervalDomain a b hab x).symm

theorem intervalResistance_eq_source (p : ℝ) (gamma : Space 1 → ℝ) (a b : ℝ) :
    intervalResistance p gamma a b=originalResistance p gamma a b := rfl

theorem intervalAffine_eq_source (a b A B : ℝ) :
    intervalAffine a b A B=affineLift a b A B := rfl

theorem intervalBoundaryFlux_eq_source (p R A B : ℝ) :
    intervalBoundaryFlux p R A B=normalizedFlux p R A B := rfl

theorem interval_full_weak_Dirichlet_existence
    (p : ℝ) (hp : 1<p) (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalOpens a b) gamma)
    (f : Space 1 → ℝ) (gf : Space 1 → Space 1)
    (hf : MemW1p (intervalOpens a b) p f gf) :
    ∃ u : Space 1 → ℝ,ContDiff ℝ ∞ u ∧
      IsWeakSolution (intervalOpens a b) p gamma u (gradient u) ∧
      SameTrace (intervalOpens a b) p u f (gradient u) gf := by
  letI : Fact (1≤ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hOmega := intervalOpens_eq_source a b hab
  rw [hOmega] at hgamma hf ⊢
  let D := intervalDomain a b hab
  have hGs := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  have hfs := (memW1p_iff_source D.carrier p f gf).mp hf
  obtain ⟨F,hF⟩ := exists_geometricDatum_of_sourceMemW1p D hp hfs
  obtain ⟨A,B,hAF⟩ := exists_affine_lift_of_every_native_datum a b hab F
  obtain ⟨u,huc,hA,hB,hu,_⟩ :=
    exists_original_interval_solution p hp a b hab gamma hGs A B
  have hTu := (interval_solution_has_trace_of_affine a b hab u hu.2.1
    huc.continuous A B hA hB).trans hAF
  refine ⟨u,huc,(weakSolution_iff_source D.carrier p gamma u (gradient u)).mpr hu,?_⟩
  apply (sameTrace_iff_source D.carrier p u f (gradient u) gf).mpr
  exact (WeakProblem.geometricTrace_eq_iff_sameTrace D hu.2.1 hfs).mp
    (hTu.trans hF.symm)

theorem interval_weak_flux_pairing_integrable
    (p : ℝ) (hp : 1<p) (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalOpens a b) gamma)
    (u : Space 1 → ℝ) (g : Space 1 → Space 1)
    (hu : IsWeakSolution (intervalOpens a b) p gamma u g)
    (H : Space 1 → ℝ) (hH : Space 1 → Space 1)
    (hMem : MemW1p (intervalOpens a b) p H hH) :
    Integrable (fluxPairDensity p gamma g hH) (domainMeasure (intervalOpens a b)) := by
  have hOmega := intervalOpens_eq_source a b hab
  rw [hOmega] at hgamma hu hMem ⊢
  let D := intervalDomain a b hab
  have hGs := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  have hus := (weakSolution_iff_source D.carrier p gamma u g).mp hu
  have hHs := (memW1p_iff_source D.carrier p H hH).mp hMem
  exact WeakProblem.fluxPairDensity_integrable D.carrier p
    (WeakProblem.coefficientBound D hGs) hp
    (WeakProblem.coefficientBound_nonneg D hGs) gamma g hH
    hGs.aestronglyMeasurable (WeakProblem.coefficientBound_abs D hGs)
    hus.2.1.gradient_memLp hHs.gradient_memLp

theorem interval_full_weak_DN_affine_formula
    (p : ℝ) (hp : 1<p) (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalOpens a b) gamma)
    (A B C D0 : ℝ) (u : Space 1 → ℝ) (g : Space 1 → Space 1)
    (hu : IsWeakSolution (intervalOpens a b) p gamma u g)
    (ht : SameTrace (intervalOpens a b) p u (intervalAffine a b A B)
      g (gradient (intervalAffine a b A B)))
    (H : Space 1 → ℝ) (hH : Space 1 → Space 1)
    (hMem : MemW1p (intervalOpens a b) p H hH)
    (hHt : SameTrace (intervalOpens a b) p H (intervalAffine a b C D0)
      hH (gradient (intervalAffine a b C D0))) :
    Integrable (fluxPairDensity p gamma g hH) (domainMeasure (intervalOpens a b)) ∧
    dnPairing (intervalOpens a b) p gamma g hH=
      intervalBoundaryFlux p (intervalResistance p gamma a b) A B*(D0-C) := by
  refine ⟨interval_weak_flux_pairing_integrable p hp a b hab gamma hgamma u g hu H hH hMem,?_⟩
  letI : Fact (1≤ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hOmega := intervalOpens_eq_source a b hab
  rw [hOmega] at hgamma hu ht hMem hHt ⊢
  let D := intervalDomain a b hab
  have hGs := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  have hus := (weakSolution_iff_source D.carrier p gamma u g).mp hu
  have hHs := (memW1p_iff_source D.carrier p H hH).mp hMem
  let fAB := affineLift a b A B
  let fCD := affineLift a b C D0
  have hAB : ContDiff ℝ 1 fAB := (affineLift_contDiff a b A B).of_le (by norm_num)
  have hCD : ContDiff ℝ 1 fCD := (affineLift_contDiff a b C D0).of_le (by norm_num)
  let F := WeakProblem.actualC1BoundaryDatum D hp fAB hAB
  let Phi := WeakProblem.actualC1BoundaryDatum D hp fCD hCD
  have hF := WeakProblem.geometricTrace_actualC1BoundaryDatum D hp fAB hAB
  have hPhi := WeakProblem.geometricTrace_actualC1BoundaryDatum D hp fCD hCD
  have htu := ((WeakProblem.geometricTrace_eq_iff_sameTrace D hus.2.1
    (WeakProblem.actual_global_C1_memW1p D p fAB hAB)).mpr ht).trans hF
  have htH := ((WeakProblem.geometricTrace_eq_iff_sameTrace D hHs
    (WeakProblem.actual_global_C1_memW1p D p fCD hCD)).mpr hHt).trans hPhi
  change WeakProblem.dnPairing D.carrier p gamma g hH=
    normalizedFlux p (originalResistance p gamma a b) A B*(D0-C)
  rw [← intervalNonlinearDN_apply hp a b hab gamma hGs hus F htu Phi hHs htH]
  exact intervalNonlinearDN_affine_response hp a b hab gamma hGs F Phi A B C D0 hF hPhi

theorem hasFullIntervalDNFormula (p : ℝ) (hp : 1<p)
    (a b : ℝ) (hab : a<b) (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalOpens a b) gamma) :
    HasFullIntervalDNFormula p a b gamma :=
  ⟨fun f gf hf => interval_full_weak_Dirichlet_existence p hp a b hab gamma hgamma f gf hf,
    fun A B C D0 u g hu ht H hH hMem hHt =>
      interval_full_weak_DN_affine_formula p hp a b hab gamma hgamma A B C D0 u g hu ht H hH hMem hHt⟩

end PalomarPaper
end
