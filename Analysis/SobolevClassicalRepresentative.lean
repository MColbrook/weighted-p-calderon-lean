/-
The weak/classical derivative identification below adapts the proof in
PDEAtlas Team, GraphSpace/Representatives/WholeSpaceClass.lean,
commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Its component dependencies are already part of the checked selective port.
-/

module

public import PowerSobolevReaction
public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.Interior
public import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalHigherOrder
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeCoordinates

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

theorem classicalDerivativeWord_ae {m r : ℕ}
    (U : W^{m,2}(ℝ^n)) (f : ℝ^n → ℝ) (hf : ContDiff ℝ r f)
    (hrep : f =ᵐ[volume] baseRepresentative U) (α : List (Fin n))
    (hα : α.length ≤ m) (hαr : α.length ≤ r) :
    PDE.iteratedPartialDeriv α f =ᵐ[volume]
      ((U : WkpAmbientOn n m 2 univ) (derivIndexOfList α hα) : ℝ^n → ℝ) := by
  have hweak := IsWkpOn.hasWeakDerivativeOn_list U.property α hα
  have hclass : HasWeakDerivativeOn univ α f (PDE.iteratedPartialDeriv α f) :=
    hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiffOn isOpen_univ hf.contDiffOn α hαr
  have hrep' : baseRepresentative U =ᵐ[domainMeasure n univ] f := by
    simpa only [domainMeasure, Measure.restrict_univ] using hrep.symm
  have hid := hweak.congr_ae hrep' Filter.EventuallyEq.rfl
  simpa only [domainMeasure, Measure.restrict_univ] using hclass.unique_ae isOpen_univ hid

theorem partialDeriv_ae_base_partialCLM
    (U : W^{k + 1,2}(ℝ^n)) (f : ℝ^n → ℝ) (hf : ContDiff ℝ 1 f)
    (hrep : f =ᵐ[volume] baseRepresentative U) (i : Fin n) :
    PDE.partialDeriv i f =ᵐ[volume] baseRepresentative (partialDerivCLM i U) := by
  have h := classicalDerivativeWord_ae U f hf hrep [i] (by simp) (by simp)
  simpa only [partialDerivCLM, baseRepresentative_derivativeWordCLM,
    PDE.iteratedPartialDeriv] using h

theorem continuous_norm_le_of_ae (f : ℝ^n → ℝ) (hf : Continuous f)
    (C : ℝ) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ C) :
    ∀ x, ‖f x‖ ≤ C := by
  have hd := volume.dense_of_ae hb
  intro x
  exact (isClosed_le hf.norm continuous_const).closure_subset_iff.mpr
    (fun _ hx => hx) (hd x)

theorem exists_uniform_C2_sobolev_representatives
    (hk : (n : ℝ) < 2 * (k : ℝ)) (hm : 3 + n / 2 ≤ k + 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ U : W^{k + 1,2}(ℝ^n),
      ∃ f : ℝ^n → ℝ, ContDiff ℝ 2 f ∧ f =ᵐ[volume] baseRepresentative U ∧
        (∀ i : Fin n, PDE.partialDeriv i f =ᵐ[volume]
          baseRepresentative (partialDerivCLM i U)) ∧
        ∀ x, ‖f x‖ ≤ A * ‖U‖ ∧
          ∀ i : Fin n, ‖PDE.partialDeriv i f x‖ ≤ A * ‖U‖ := by
  have hk1 : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by norm_num; linarith
  obtain ⟨A0, hA0, hb0⟩ := exists_wholeHk_ae_bound hk1
  obtain ⟨A1, hA1, hb1⟩ := exists_wholeHk_ae_bound hk
  let A := max A0 A1
  refine ⟨A, hA0.trans (le_max_left _ _), ?_⟩
  intro U
  obtain ⟨f, hf, hrep⟩ := exists_contDiffAt_representative_of_order
    (n := n) (k := 2) (m := k + 1) (NeZero.pos n) isOpen_univ U hm
  have hf2 : ContDiff ℝ 2 f :=
    contDiff_iff_contDiffAt.mpr (fun x => hf x (mem_univ x))
  have hrep' : f =ᵐ[volume] baseRepresentative U := by
    simpa only [domainMeasure, Measure.restrict_univ] using hrep
  have hD (i : Fin n) : PDE.partialDeriv i f =ᵐ[volume]
      baseRepresentative (partialDerivCLM i U) :=
    partialDeriv_ae_base_partialCLM U f (hf2.of_le (by norm_num)) hrep' i
  have hfbound : ∀ x, ‖f x‖ ≤ A0 * ‖U‖ := by
    apply continuous_norm_le_of_ae f hf2.continuous
    filter_upwards [hrep', hb0 U] with x hx hb
    simpa only [hx, Real.norm_eq_abs] using hb
  have hDbound (i : Fin n) : ∀ x, ‖PDE.partialDeriv i f x‖ ≤ A1 * ‖U‖ := by
    have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf2.fderiv_right (by norm_num)
    have hcont : Continuous (PDE.partialDeriv i f) :=
      (hdf.clm_apply contDiff_const).continuous
    apply continuous_norm_le_of_ae _ hcont
    filter_upwards [hD i, hb1 (partialDerivCLM i U)] with x hx hb
    rw [hx, Real.norm_eq_abs]
    exact hb.trans (mul_le_mul_of_nonneg_left (norm_partialDeriv_le i U)
      (zero_le_one.trans hA1))
  refine ⟨f, hf2, hrep', hD, ?_⟩
  intro x
  exact ⟨(hfbound x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg U)),
    fun i => (hDbound i x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U))⟩


end

end WeightedCalderon.Nonlinear
