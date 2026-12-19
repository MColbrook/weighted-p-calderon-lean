module
public import PDE.Analysis.Calculus.CompactParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
/-! Actual all-finite smoothness of a compactly indexed integral.
A globally smooth function on the ambient product supplies its ACTUAL
parameter derivative; the compact index supplies local domination.
No caller derivative-reading/budget/continuity certificate is introduced.
Codex AI extends the attributed pinned PDEAtlas
compact-index C1 theorem by genuine finite-order induction. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactParametricIntegral
open MeasureTheory Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P Z T : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace T] [CompactSpace T]
  [MeasurableSpace T] [OpensMeasurableSpace T]
  (μ : Measure T) [IsFiniteMeasure μ]
  (η : T → Z) (hη : Continuous η)

include hη

theorem actual_hasFDerivAt_compact_joint_integral
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (g : P × Z → B) (hg : ContDiff ℝ ∞ g) (x : P) :
    HasFDerivAt (fun y => ∫ t, g (y,η t) ∂μ)
      (∫ t, (fderiv ℝ g (x,η t)).comp
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z)) ∂μ) x := by
  let D : P × Z → P →L[ℝ] B := fun q =>
    (fderiv ℝ g q).comp ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z))
  have hD : ContDiff ℝ ∞ D :=
    (contDiff_infty_iff_fderiv.mp hg).2.clm_comp contDiff_const
  have hf0 : Continuous (fun q : P × T => g (q.1,η q.2)) :=
    hg.continuous.comp (continuous_fst.prodMk (hη.comp continuous_snd))
  have hD0 : Continuous (fun q : P × T => D (q.1,η q.2)) :=
    hD.continuous.comp (continuous_fst.prodMk (hη.comp continuous_snd))
  refine PDE.hasFDerivAt_integral_of_compact (μ := μ)
    (f := fun y t => g (y,η t)) (D := fun y t => D (y,η t)) hf0 hD0 ?_ x
  intro y t
  have hp : HasFDerivAt (fun q : P => (q,η t))
      ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) (η t) y)
  have h := (hg.differentiable (by simp) (y,η t)).hasFDerivAt.comp y hp
  simpa only [Function.comp_def,D] using h

private theorem actual_contDiff_nat_compact_joint_integral
    (n : ℕ) (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (g : P × Z → B) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ n (fun x => ∫ t, g (x,η t) ∂μ) := by
  induction n generalizing B with
  | zero =>
      apply contDiff_zero.mpr
      exact PDE.continuous_integral_of_compact (μ := μ)
        (hg.continuous.comp (continuous_fst.prodMk (hη.comp continuous_snd)))
  | succ n ih =>
      let D : P × Z → P →L[ℝ] B := fun q =>
        (fderiv ℝ g q).comp ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z))
      have hD : ContDiff ℝ ∞ D :=
        (contDiff_infty_iff_fderiv.mp hg).2.clm_comp contDiff_const
      have hInt := actual_hasFDerivAt_compact_joint_integral μ η hη B g hg
      have hDeriv : fderiv ℝ (fun x => ∫ t, g (x,η t) ∂μ) =
          (fun x => ∫ t, D (x,η t) ∂μ) :=
        funext fun x => (hInt x).fderiv
      have hReg := ih (P →L[ℝ] B) D hD
      change ContDiff ℝ ((n : ℕ∞ω)+1) (fun x => ∫ t, g (x,η t) ∂μ)
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (hInt x).differentiableAt,by simp,?_⟩
      simpa only [hDeriv] using hReg

theorem actual_contDiff_compact_joint_integral
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (g : P × Z → B) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ∫ t, g (x,η t) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  exact actual_contDiff_nat_compact_joint_integral μ η hη n B g hg

end WeightedCalderon.CompactParametricIntegral
end
