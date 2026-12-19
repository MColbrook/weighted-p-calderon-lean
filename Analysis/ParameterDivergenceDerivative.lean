module

public import LocalWeightApproximation

/-!
# Actual parameter differentiation commutes with Euclidean divergence

This is the genuine mixed Fréchet derivative theorem, using Mathlib's
symmetry of the second derivative. It requires local C² only and produces
an actual HasDerivAt statement for the literal differential expression.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff InnerProductSpace

noncomputable section

section Evaluation

variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_fderiv_const_eval (F : D → G) (z v w : D)
    (hDF : DifferentiableAt ℝ (fderiv ℝ F) z) :
    fderiv ℝ (fun y => fderiv ℝ F y v) z w = fderiv ℝ (fderiv ℝ F) z w v := by
  rw [fderiv_clm_apply hDF (differentiableAt_const v)]
  simp

end Evaluation

variable {ι : Type} [Fintype ι]

theorem euclideanDivergence_parameter_slice (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (t : ℝ) (hF : DifferentiableAt ℝ F (x, t)) :
    euclideanDivergence (fun y => F (y, t)) x =
      ∑ i, fderiv ℝ F (x, t) (EuclideanSpace.basisFun ι ℝ i, 0) i := by
  have hslow := hasFDerivAt_slowSlice F x t hF
  unfold euclideanDivergence
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_component _ x hslow.differentiableAt i, hslow.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, waveCoordinate_apply]

theorem hasDerivAt_euclideanDivergence_parameter
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (t : ℝ) (hF : ContDiffAt ℝ 2 F (x, t)) :
    HasDerivAt (fun r => euclideanDivergence (fun y => F (y, r)) x)
      (euclideanDivergence (fun y => deriv (fun r => F (y, r)) t) x) t := by
  classical
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hevent : ∀ᶠ z in nhds (x, t), DifferentiableAt ℝ F z :=
    (hF.eventually (by norm_num)).mono (fun z hz => hz.differentiableAt (by norm_num))
  let vi (i : ι) : EuclideanSpace ℝ ι × ℝ := (EuclideanSpace.basisFun ι ℝ i, 0)
  let vt : EuclideanSpace ℝ ι × ℝ := (0, 1)
  have hi (i : ι) : HasDerivAt (fun r => fderiv ℝ F (x, r) (vi i) i)
      (fderiv ℝ (fderiv ℝ F) (x, t) vt (vi i) i) t := by
    have hQ : DifferentiableAt ℝ (fun z => fderiv ℝ F z (vi i)) (x, t) :=
      hDF.clm_apply (differentiableAt_const _)
    have ht := hasDerivAt_fastSlice (fun z => fderiv ℝ F z (vi i)) x t hQ
    rw [fderiv_fderiv_const_eval F (x, t) (vi i) (0, 1) hDF] at ht
    have hc := (waveCoordinate i).hasFDerivAt.comp_hasDerivAt t ht
    simpa only [waveCoordinate_apply, Function.comp_def, vt] using! hc
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i hi' => hi i)
  have heq : (fun r => euclideanDivergence (fun y => F (y, r)) x) =ᶠ[nhds t]
      fun r => ∑ i, fderiv ℝ F (x, r) (vi i) i := by
    have hlift : Tendsto (fun r : ℝ => (x, r)) (nhds t) (nhds (x, t)) :=
      (continuous_const.prodMk continuous_id).tendsto t
    filter_upwards [hlift.eventually hevent] with r hr
    exact euclideanDivergence_parameter_slice F x r hr
  have hslowEq : (fun y => deriv (fun r => F (y, r)) t) =ᶠ[nhds x]
      fun y => fderiv ℝ F (y, t) vt := by
    have hlift : Tendsto (fun y : EuclideanSpace ℝ ι => (y, t)) (nhds x) (nhds (x, t)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [hlift.eventually hevent] with y hy
    exact (hasDerivAt_fastSlice F y t hy).deriv
  have hQt : DifferentiableAt ℝ (fun z => fderiv ℝ F z vt) (x, t) :=
    hDF.clm_apply (differentiableAt_const _)
  have hvalue : (∑ i, fderiv ℝ (fderiv ℝ F) (x, t) vt (vi i) i) =
      euclideanDivergence (fun y => deriv (fun r => F (y, r)) t) x := by
    rw [euclideanDivergence_eq_of_eventuallyEq _ _ x hslowEq,
      euclideanDivergence_parameter_slice _ x t hQt]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [fderiv_fderiv_const_eval F (x, t) vt (EuclideanSpace.basisFun ι ℝ i, 0) hDF]
    exact congrArg (fun w : EuclideanSpace ℝ ι => w i)
      (hF.isSymmSndFDerivAt (by norm_num) vt (vi i))
  rw [hvalue] at hsum
  exact hsum.congr_of_eventuallyEq heq

end

end WeightedCalderon.Profile
