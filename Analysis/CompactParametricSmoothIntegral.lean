module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Smooth integration over a fixed genuine compact set.
The parameter derivative and every finite smoothness order are DERIVED from
joint smoothness using compact bounds and actual dominated differentiation.
No derivative-of-integral certificate is assumed.
Codex AI. Reuses attributed Mathlib dominated
parametric differentiation (Patrick Massot), compact integration and calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactParameterIntegral
open Set MeasureTheory Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def parameterDerivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → Y → F) (z : P) (y : Y) : P →L[ℝ] F :=
  (fderiv ℝ (Function.uncurry f) (z,y)).comp (ContinuousLinearMap.inl ℝ P Y)

theorem parameterDerivative_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → Y → F) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (parameterDerivative f)) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem parameterDerivative_hasFDerivAt {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → Y → F) (hf : ContDiff ℝ ∞ (Function.uncurry f)) (z : P) (y : Y) :
    HasFDerivAt (fun v : P => f v y) (parameterDerivative f z y) z := by
  have hj : HasFDerivAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) (z,y)) (z,y) :=
    (hf.differentiable (by simp) (z,y)).hasFDerivAt
  have hp : HasFDerivAt (fun v : P => (v,y)) (ContinuousLinearMap.inl ℝ P Y) z := by
    have hL : (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Y) =
        ContinuousLinearMap.inl ℝ P Y := by ext v <;> rfl
    rw [← hL]
    exact (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
  exact hj.comp z hp

private theorem compact_norm_bound {Z : Type} [NormedAddCommGroup Z]
    (A : P × Y → Z) (hA : Continuous A) (S : Set (P × Y)) (hS : IsCompact S) :
    ∃ M : ℝ, ∀ q ∈ S, ‖A q‖ ≤ M := by
  obtain ⟨M,hM⟩ := hS.bddAbove_image hA.norm.continuousOn
  exact ⟨M,fun q hq => hM (mem_image_of_mem _ hq)⟩

theorem compact_parametric_integral_hasFDerivAt {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : P → Y → F) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (K : Set Y) (hK : IsCompact K) (z : P) :
    HasFDerivAt (fun v : P => ∫ y in K, f v y)
      (∫ y in K, parameterDerivative f z y) z := by
  let A : P → Y → P →L[ℝ] F := parameterDerivative f
  have hA : Continuous (Function.uncurry A) :=
    (parameterDerivative_smooth f hf).continuous
  obtain ⟨U,hU,hUnhds⟩ := exists_compact_mem_nhds z
  obtain ⟨M,hM⟩ := compact_norm_bound (Function.uncurry A) hA (U ×ˢ K) (hU.prod hK)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := U) (F' := A)
    (μ := volume.restrict K) (bound := fun _ => M) hUnhds
  · exact Filter.Eventually.of_forall (fun v =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  · exact (hA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    intro v hv
    exact hM (v,y) ⟨hv,hy⟩
  · exact integrableOn_const hK.measure_ne_top
  · exact Filter.Eventually.of_forall (fun y v _ => parameterDerivative_hasFDerivAt f hf v y)

private theorem compact_parametric_integral_nat (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : P → Y → F) (hf : ContDiff ℝ ∞ (Function.uncurry f))
      (K : Set Y) (hK : IsCompact K),
      ContDiff ℝ n (fun z : P => ∫ y in K, f z y) := by
  induction n with
  | zero =>
      intro F _ _ _ f hf K hK
      exact contDiff_zero.mpr (continuous_parametric_integral_of_continuous hf.continuous hK)
  | succ n ih =>
      intro F _ _ _ f hf K hK
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun z => ∫ y in K, parameterDerivative f z y, ?_, ?_⟩
      · exact ih (P →L[ℝ] F) (parameterDerivative f) (parameterDerivative_smooth f hf) K hK
      · exact compact_parametric_integral_hasFDerivAt f hf K hK

theorem contDiff_compact_parametric_integral {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : P → Y → F) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (K : Set Y) (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun z : P => ∫ y in K, f z y) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro n _
  exact compact_parametric_integral_nat n F f hf K hK

end WeightedCalderon.CompactParameterIntegral
