module

public import HalfspaceUpperTailState
public import NativeCutoffRestrictionIdentity

/-! Actual native H1 cutoff rows on an open window, with no support-inside-domain.
Base graph uniqueness on the real intersection proves local agreement of every
weak row. A genuine upper tail then gives its actual interior-window gradient
energy bounded by the true cutoff graph gradient norm. No H10, trace, boundary
continuity, desired row or norm certificate is assumed.
Reuse attributed native graph restriction/uniqueness and actual hard-tail
derivatives. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem native_H1_cutoff_row_on_open_window {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hone : ∀ x ∈ O,η.toFun x=1)
    (U : WkpSpaceOn n 1 2 Ω) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,x ∈ O →
      wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM η U) x=
        wkpCoordinateCLM (singleDerivIndex n i) U x := by
  let N := O ∩ Ω
  have hN : IsOpen N := hO.inter hΩ
  have hsub : N ⊆ Ω := inter_subset_right
  have heq : restrictCLM hN.measurableSet hsub (cutoffCLM η U)=
      restrictCLM hN.measurableSet hsub U := by
    apply WkpSpaceOn.ext_of_base_ae hN
    filter_upwards [restrictCLM_apply_ae hN.measurableSet hsub
        (cutoffCLM η U) (baseIndex n 1),
      restrictCLM_apply_ae hN.measurableSet hsub U (baseIndex n 1),
      (cutoffCLM_base_apply_ae η U).filter_mono
        (ae_mono (domainMeasure_le hsub)),
      ae_restrict_mem hN.measurableSet] with x hl hr hc hx
    change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub (cutoffCLM η U)) x=
      wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub U) x
    change wkpBaseCoordinateCLM (cutoffCLM η U) x=
      η.toFun x*wkpBaseCoordinateCLM U x at hc
    change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub (cutoffCLM η U)) x=
      wkpBaseCoordinateCLM (cutoffCLM η U) x at hl
    change wkpBaseCoordinateCLM (restrictCLM hN.measurableSet hsub U) x=
      wkpBaseCoordinateCLM U x at hr
    rw [hl,hr,hc,hone x hx.1,one_mul]
  have hrow : ∀ᵐ x ∂domainMeasure n N,
      wkpCoordinateCLM (singleDerivIndex n i) (cutoffCLM η U) x=
        wkpCoordinateCLM (singleDerivIndex n i) U x := by
    filter_upwards [restrictCLM_apply_ae hN.measurableSet hsub
        (cutoffCLM η U) (singleDerivIndex n i),
      restrictCLM_apply_ae hN.measurableSet hsub U (singleDerivIndex n i)] with x hl hr
    exact hl.symm.trans ((congrArg (fun V => wkpCoordinateCLM (singleDerivIndex n i) V x)
      heq).trans hr)
  have hmeasure : domainMeasure n N=(domainMeasure n Ω).restrict O := by
    simp only [domainMeasure,Measure.restrict_restrict hO.measurableSet,N,inter_comm]
  rw [hmeasure] at hrow
  exact (ae_restrict_iff' hO.measurableSet).mp hrow

theorem native_halfspace_upper_window_gradient_le_cutoff {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O)
    (k : ℝ) (hk : 0 ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hone : ∀ x ∈ O,η.toFun x=1) :
    (∑ i : Fin (m+1),∫ x in O ∩ {x | k < wkpBaseCoordinateCLM U x},
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
      ‖wkpGradientCLM (cutoffCLM η (halfspaceUpperTailState k hk U))‖^2 := by
  let T := halfspaceUpperTailState k hk U
  let V := cutoffCLM η T
  let E := O ∩ {x | k < wkpBaseCoordinateCLM U x}
  have hE : MeasurableSet E := hO.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hcoord (i : Fin (m+1)) :
      (∫ x in E,(wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) V‖^2 := by
    have hrow := native_H1_cutoff_row_on_open_window (HalfSpace.isOpen_upper (m+1))
      O hO η hone T i
    have hrep : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E →
        wkpCoordinateCLM (singleDerivIndex (m+1) i) V x=
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x := by
      filter_upwards [hrow,halfspaceUpperTailState_derivative_ae k hk U i] with x hc ht hx
      have hcx := hc hx.1
      change wkpCoordinateCLM (singleDerivIndex (m+1) i) V x=_ at hcx
      have hpos : k < wkpBaseCoordinateCLM U x := hx.2
      rw [hcx,ht,if_pos hpos]
    calc
      _ = ∫ x in E,(wkpCoordinateCLM (singleDerivIndex (m+1) i) V x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) := by
        apply integral_congr_ae
        filter_upwards [hrep.filter_mono (ae_mono Measure.restrict_le_self),
          ae_restrict_mem hE] with x hx hxe
        exact congrArg (fun t : ℝ => t^2) (hx hxe).symm
      _ ≤ ∫ x,(wkpCoordinateCLM (singleDerivIndex (m+1) i) V x)^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) :=
        setIntegral_le_integral (Lp.memLp _).integrable_sq (.of_forall fun _ => sq_nonneg _)
      _ = _ := (Lp.norm_sq_eq_integral_sq _).symm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have heq : ‖wkpGradientCLM V‖^2=
      ∑ i : Fin (m+1),‖wkpCoordinateCLM (singleDerivIndex (m+1) i) V‖^2 :=
    Lp.norm_euclideanTuple_sq _
  exact hsum.trans_eq heq.symm

end WeightedCalderon.CriticalRegularity
