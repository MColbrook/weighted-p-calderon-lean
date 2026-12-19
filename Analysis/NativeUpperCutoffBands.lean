module

public import NativeH1WindowRows

/-! Exact positive level bands for an actual native cutoff upper tail.
No PDE is used. On a true open ball where the smooth cutoff is one,
the base and all weak rows of its upper-tail graph are identified.
Positive shifted high/strip measures and the actual summed band energy
therefore equal those of the original state. This is the function-level
transport used with a separately constructed genuine H10 tail test.
Reuse attributed native cutoff/local weak uniqueness and upper-tail chain
proofs, pinned PDEAtlas weak graphs and Mathlib AE measure/integral rules.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem upper_tail_high_iff (s k0 b : ℝ) (hb : k0 < b) :
    b-k0 ≤ max (s-k0) 0 ↔ b ≤ s := by
  by_cases h : k0 ≤ s
  · rw [max_eq_left (sub_nonneg.mpr h)]
    constructor <;> intro hh <;> linarith
  · have hs : s < k0 := lt_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr hs.le)]
    constructor <;> intro hh <;> linarith

theorem upper_tail_strip_iff (s k0 a b : ℝ) (ha : k0 ≤ a) :
    (a-k0 < max (s-k0) 0 ∧ max (s-k0) 0 < b-k0) ↔ (a < s ∧ s < b) := by
  by_cases h : k0 ≤ s
  · rw [max_eq_left (sub_nonneg.mpr h)]
    constructor
    · rintro ⟨h1,h2⟩
      constructor <;> linarith
    · rintro ⟨h1,h2⟩
      constructor <;> linarith
  · have hs : s < k0 := lt_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr hs.le)]
    constructor
    · rintro ⟨h1,h2⟩
      linarith
    · rintro ⟨h1,h2⟩
      linarith

theorem native_upper_cutoff_ball_bands {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ)
    (hone : ∀ x ∈ ball P R,η.toFun x=1)
    (k0 a b : ℝ) (hk0 : 0 ≤ k0) (ha : k0 ≤ a) (hab : a < b) :
    let T := halfspaceUpperTailState k0 hk0 U;
    let V := cutoffCLM (squaredCutoff η) T;
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball P R ∩ {x | b-k0 ≤ wkpBaseCoordinateCLM V x})=
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x})) ∧
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball P R ∩ {x | a-k0 < wkpBaseCoordinateCLM V x ∧
        wkpBaseCoordinateCLM V x < b-k0})=
      (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b})) ∧
    (∑ i : Fin (m+1),∫ x in ball P R ∩
      {x | a-k0 < wkpBaseCoordinateCLM V x ∧ wkpBaseCoordinateCLM V x < b-k0},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) V x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))=
    ∑ i : Fin (m+1),∫ x in ball P R ∩
      {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) := by
  intro T V
  let ψ := squaredCutoff η
  have hψ : ∀ x ∈ ball P R,ψ.toFun x=1 := by
    intro x hx
    change η.toFun x*η.toFun x=1
    rw [hone x hx,one_mul]
  have hb : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P R →
      wkpBaseCoordinateCLM V x=max (wkpBaseCoordinateCLM U x-k0) 0 := by
    filter_upwards [cutoffCLM_base_apply_ae ψ T,halfspaceUpperTailState_base_ae k0 hk0 U]
      with x hc ht hx
    change wkpBaseCoordinateCLM (cutoffCLM ψ T) x=ψ.toFun x*wkpBaseCoordinateCLM T x at hc
    change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM U x-k0) 0 at ht
    change wkpBaseCoordinateCLM (cutoffCLM ψ T) x=_
    rw [hc,hψ x hx,one_mul,ht]
  have hhi : (ball P R ∩ {x | b-k0 ≤ wkpBaseCoordinateCLM V x})
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x}) := by
    filter_upwards [hb] with x hx
    apply propext
    by_cases hball : x ∈ ball P R
    · simp only [mem_inter_iff,mem_setOf_eq,hball,true_and]
      rw [hx hball]
      exact upper_tail_high_iff _ k0 b (ha.trans_lt hab)
    · simp only [mem_inter_iff,hball,false_and]
  have hst : (ball P R ∩ {x | a-k0 < wkpBaseCoordinateCLM V x ∧
      wkpBaseCoordinateCLM V x < b-k0})
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      (ball P R ∩ {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b}) := by
    filter_upwards [hb] with x hx
    apply propext
    by_cases hball : x ∈ ball P R
    · simp only [mem_inter_iff,mem_setOf_eq,hball,true_and]
      rw [hx hball]
      exact upper_tail_strip_iff _ k0 a b ha
    · simp only [mem_inter_iff,hball,false_and]
  refine ⟨measureReal_congr hhi,measureReal_congr hst,?_⟩
  have hEvent : MeasurableSet (ball P R ∩
      {x | a < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b}) :=
    isOpen_ball.measurableSet.inter
      (measurableSet_Ioo.preimage (Lp.stronglyMeasurable _).measurable)
  apply Finset.sum_congr rfl
  intro i hi
  rw [setIntegral_congr_set hst]
  apply integral_congr_ae
  have hrow := native_H1_cutoff_row_on_open_window (HalfSpace.isOpen_upper (m+1))
    (ball P R) isOpen_ball ψ hψ T i
  filter_upwards [hrow.filter_mono (ae_mono Measure.restrict_le_self),
    (halfspaceUpperTailState_derivative_ae k0 hk0 U i).filter_mono
      (ae_mono Measure.restrict_le_self),ae_restrict_mem hEvent] with x hc ht hx
  change (wkpCoordinateCLM (singleDerivIndex (m+1) i) (cutoffCLM ψ T) x)^2=_
  rw [hc hx.1,ht,if_pos (ha.trans_lt hx.2.1)]

end WeightedCalderon.CriticalRegularity
