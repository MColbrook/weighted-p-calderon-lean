module

public import CoefficientProductSupport

/-! # Actual Sobolev graph sums and their genuine function representatives -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

noncomputable section

variable {n m : ℕ}

theorem finite_L2_sum_coe_ae {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (F : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, F i : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j), ih] with x hx hy
    simp only [Pi.add_apply, hy] at hx
    simpa only [Finset.sum_insert hi] using hx

theorem exists_actualSobolev_finite_sum_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ^n → ℝ) (B : ℝ)
    (hU : ∀ i, ∃ U : WkpSpaceOn n m 2 univ,
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume] f i ∧ ‖U‖ ≤ B) :
    ∃ U : WkpSpaceOn n m 2 univ,
      (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume] (fun x => ∑ i, f i x) ∧
      ‖U‖ ≤ (Fintype.card ι : ℝ) * B := by
  classical
  choose U hbase hnorm using hU
  refine ⟨∑ i, U i, ?_, ?_⟩
  · rw [map_sum]
    have hall : ∀ᵐ x ∂volume, ∀ i : ι, wkpBaseCoordinateCLM (U i) x = f i x :=
      ae_all_iff.mpr hbase
    have hs : ((∑ i, wkpBaseCoordinateCLM (U i) : DerivLp n 2 univ) : ℝ^n → ℝ) =ᵐ[volume]
        (fun x => ∑ i, wkpBaseCoordinateCLM (U i) x) := by
      simpa only [domainMeasure, Measure.restrict_univ] using!
        finite_L2_sum_coe_ae (μ := domainMeasure n univ) Finset.univ
          (fun i => wkpBaseCoordinateCLM (U i))
    filter_upwards [hs, hall] with x hx hxi
    rw [hx]
    exact Finset.sum_congr rfl (fun i _ => hxi i)
  · calc
      ‖∑ i, U i‖ ≤ ∑ i, ‖U i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hnorm i)
      _ = _ := by simp


end

end WeightedCalderon.Nonlinear
