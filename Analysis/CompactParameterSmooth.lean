module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine smooth compact parameter integrals, including operator outputs.
Local derivative domination is DERIVED from compact closed-ball products.
The proof generalizes this project's ParametricSmooth interval argument
to actual compact subsets of Euclidean source space. Reuse: Mathlib
dominated Frechet differentiation (Apache-2.0, Yury Kudryashov and
contributors) at 56a005855ea17e0b0958f73ec801ae140b0a1679.
New compact-source generalization: Codex AI.
No smooth-integral or derivative-interchange certificate is supplied. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.Parametric

open Set Filter MeasureTheory
open scoped Topology ContDiff

universe v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

def compactPartialFirst (F : E × Y → G) (z : E × Y) : E →L[ℝ] G :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E Y)

theorem compactPartialFirst_contDiff
    (F : E × Y → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (compactPartialFirst F) :=
  (hF.fderiv_right (by simp)).clm_comp contDiff_const

theorem compactPartialFirst_hasFDerivAt
    (F : E × Y → G) (hF : ContDiff ℝ ∞ F) (x : E) (y : Y) :
    HasFDerivAt (fun z => F (z,y)) (compactPartialFirst F (x,y)) x := by
  have hpair : HasFDerivAt (fun z : E => (z,y))
      (ContinuousLinearMap.inl ℝ E Y) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E Y).hasFDerivAt (x := x)).add_const (0,y)
  exact ((hF.differentiable (by simp) (x,y)).hasFDerivAt.comp x hpair)

theorem hasFDerivAt_compactIntegral [ProperSpace E] [CompleteSpace G]
    (F : E × Y → G) (hF : ContDiff ℝ ∞ F)
    (K : Set Y) (hK : IsCompact K) (x₀ : E) :
    HasFDerivAt (fun x => ∫ y in K, F (x,y))
      (∫ y in K, compactPartialFirst F (x₀,y)) x₀ := by
  letI : IsFiniteMeasure ((volume : Measure Y).restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hD : Continuous (compactPartialFirst F) :=
    (compactPartialFirst_contDiff F hF).continuous
  have hprod : IsCompact (Metric.closedBall x₀ (1 : ℝ) ×ˢ K) :=
    (isCompact_closedBall x₀ 1).prod hK
  obtain ⟨C,hC⟩ := hprod.exists_bound_of_continuousOn hD.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1))
  · exact Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy x hx
    exact hC (x,y) ⟨hx,hy⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun y x _ => compactPartialFirst_hasFDerivAt F hF x y

theorem contDiff_compactIntegral_nat [ProperSpace E] (k : ℕ) :
    ∀ {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (F : E × Y → H), ContDiff ℝ ∞ F →
      ∀ (K : Set Y), IsCompact K →
        ContDiff ℝ (k : ℕ∞ω) (fun x => ∫ y in K, F (x,y)) := by
  induction k with
  | zero =>
      intro H _ _ _ F hF K hK
      have hd : Differentiable ℝ (fun x => ∫ y in K, F (x,y)) :=
        fun x => (hasFDerivAt_compactIntegral F hF K hK x).differentiableAt
      exact contDiff_zero.mpr hd.continuous
  | succ k ih =>
      intro H _ _ _ F hF K hK
      have hd : Differentiable ℝ (fun x => ∫ y in K, F (x,y)) :=
        fun x => (hasFDerivAt_compactIntegral F hF K hK x).differentiableAt
      have hderiv : fderiv ℝ (fun x => ∫ y in K, F (x,y)) =
          fun x => ∫ y in K, compactPartialFirst F (x,y) :=
        funext fun x => (hasFDerivAt_compactIntegral F hF K hK x).fderiv
      rw [show ((k+1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω)+1 by simp,contDiff_succ_iff_fderiv]
      refine ⟨hd,by simp,?_⟩
      rw [hderiv]
      exact ih (compactPartialFirst F) (compactPartialFirst_contDiff F hF) K hK

theorem contDiff_compactIntegral [ProperSpace E] [CompleteSpace G]
    (F : E × Y → G) (hF : ContDiff ℝ ∞ F) (K : Set Y) (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun x => ∫ y in K, F (x,y)) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_compactIntegral_nat k F hF K hK

end WeightedCalderon.Parametric
end
