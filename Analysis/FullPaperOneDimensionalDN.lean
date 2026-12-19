module
public import FullPaperIntervalDNFormula
public import FullPaperCommonTraceWeakDNSourceBridge
public import ActualOneDimensionalReflectedWeights
/-! Exact mathematical P003 companion: original interval DN depends only on
the stated integral, with nonvacuous full weak traces and a distinct smooth
positive pair. No family/DN certificate is assumed. Codex AI boundary assembly;
generic common-trace and reflected-weight leaves: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon WeightedCalderon.OneDimensional
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sameNonlinearDN_interval_of_resistance_eq
    (p : ℝ) (hp : 1<p) (a b : ℝ) (hab : a<b) (gamma1 gamma2 : Space 1 → ℝ)
    (hgamma1 : SmoothPositiveWeight (intervalOpens a b) gamma1)
    (hgamma2 : SmoothPositiveWeight (intervalOpens a b) gamma2)
    (hR : intervalResistance p gamma1 a b=intervalResistance p gamma2 a b) :
    SameNonlinearDN (intervalOpens a b) p gamma1 gamma2 := by
  letI : Fact (1≤ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hOmega := intervalOpens_eq_source a b hab
  rw [hOmega] at hgamma1 hgamma2 ⊢
  let D := intervalDomain a b hab
  have hG1 := (smoothWeight_iff_source D.carrier gamma1).mp hgamma1
  have hG2 := (smoothWeight_iff_source D.carrier gamma2).mp hgamma2
  apply sameNonlinearDN_of_weakDN_equality_on_common_trace D hp gamma1 gamma2 hG1 hG2
  intro u1 g1 hu1 u2 g2 hu2 hTrace
  obtain ⟨F,hF⟩ := exists_geometricDatum_of_sourceMemW1p D hp hu1.2.1
  have hF2 := hTrace.symm.trans hF
  have hMap := intervalNonlinearDN_eq_of_resistance_eq hp a b hab gamma1 gamma2 hG1 hG2 hR
  calc
    WeakProblem.weakDN D hG1 hu1=intervalNonlinearDN hp a b hab gamma1 hG1 F :=
      (intervalNonlinearDN_eq_weakDN hp a b hab gamma1 hG1 hu1 F hF).symm
    _ = intervalNonlinearDN hp a b hab gamma2 hG2 F :=
      congrArg (fun T => T F) hMap
    _ = WeakProblem.weakDN D hG2 hu2 :=
      intervalNonlinearDN_eq_weakDN hp a b hab gamma2 hG2 hu2 F hF2

theorem exists_distinct_interval_weights_same_fullDN (p : ℝ) (hp : 1<p) :
    ∃ gamma1 gamma2 : Space 1 → ℝ,
      ContDiff ℝ ∞ gamma1 ∧ ContDiff ℝ ∞ gamma2 ∧
      (∀ x,0 < gamma1 x ∧ 0 < gamma2 x) ∧
      (∀ x∈closure ((intervalOpens 0 1 : TopologicalSpace.Opens (Space 1)) : Set (Space 1)),
        1≤gamma1 x ∧ gamma1 x≤Real.exp 1 ∧
          1≤gamma2 x ∧ gamma2 x≤Real.exp 1) ∧
      gamma1 (intervalPoint (1/4))<gamma2 (intervalPoint (1/4)) ∧
      ¬EqOn gamma1 gamma2 ((intervalOpens 0 1 : TopologicalSpace.Opens (Space 1)) : Set (Space 1)) ∧
      intervalResistance p gamma1 0 1=intervalResistance p gamma2 0 1 ∧
      SameNonlinearDN (intervalOpens 0 1) p gamma1 gamma2 := by
  obtain ⟨g1,g2,hg1,hg2,hpos,hBounds,hQuarter,hStrict,_,hR⟩ :=
    exists_actual_distinct_equal_resistance_exponential_weights p hp
  let gamma1 : Space 1 → ℝ := fun x => g1 (x 0)
  let gamma2 : Space 1 → ℝ := fun x => g2 (x 0)
  have hGamma1 : ContDiff ℝ ∞ gamma1 := hg1.comp coordinate.contDiff
  have hGamma2 : ContDiff ℝ ∞ gamma2 := hg2.comp coordinate.contDiff
  have hPos : ∀ x : Space 1,0 < gamma1 x ∧ 0 < gamma2 x := fun x => hpos (x 0)
  have hGs1 : SmoothPositiveWeight (intervalOpens 0 1) gamma1 :=
    ⟨⟨⊤,subset_univ _,hGamma1.contDiffOn⟩,fun x _ => (hPos x).1⟩
  have hGs2 : SmoothPositiveWeight (intervalOpens 0 1) gamma2 :=
    ⟨⟨⊤,subset_univ _,hGamma2.contDiffOn⟩,fun x _ => (hPos x).2⟩
  have hR0 : intervalResistance p gamma1 0 1=intervalResistance p gamma2 0 1 := hR
  refine ⟨gamma1,gamma2,hGamma1,hGamma2,hPos,?_,?_,?_,hR0,
    sameNonlinearDN_interval_of_resistance_eq p hp 0 1 (by norm_num) gamma1 gamma2 hGs1 hGs2 hR0⟩
  · intro x hx
    have hOmega := intervalOpens_eq_source (0:ℝ) 1 (by norm_num)
    rw [hOmega] at hx
    exact hBounds (x 0) ((closure_intervalDomain 0 1 (by norm_num) x).mp hx)
  · exact hStrict
  · intro hEq
    have hPoint : intervalPoint (1/4)∈((intervalOpens 0 1 : TopologicalSpace.Opens (Space 1)) : Set (Space 1)) := by
      change 0 < (1/4:ℝ) ∧ (1/4:ℝ)<1
      norm_num
    exact (ne_of_lt hStrict) (hEq hPoint)

theorem one_dimensional_DN_integral_dependence : OneDimensionalDNIntegralDependence := by
  constructor
  · intro p hp a b hab gamma hgamma
    refine ⟨?_,hasFullIntervalDNFormula p hp a b hab gamma hgamma,?_⟩
    · have hOmega := intervalOpens_eq_source a b hab
      rw [hOmega] at hgamma
      exact originalResistance_pos p a b hab gamma hgamma
    · intro gamma2 hgamma2 hR
      exact sameNonlinearDN_interval_of_resistance_eq p hp a b hab gamma gamma2 hgamma hgamma2 hR
  · exact exists_distinct_interval_weights_same_fullDN

end PalomarPaper
end
