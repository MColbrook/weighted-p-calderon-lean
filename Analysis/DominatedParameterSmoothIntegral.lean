module
public import CompactParametricSmoothIntegral

/-! Genuine smooth Bochner parameter integration from ALL actual parameter
Frechet-jet majorants. Every derivative is proved by the pinned dominated
differentiation theorem; induction supplies every finite regularity order.
This general analytic helper is used for actual Schwartz quantization.
Codex AI; Mathlib dominated calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactParameterIntegral
open Set MeasureTheory Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

def DominatedParameterJets (f : P → Y → G) (μ : Measure Y) : Prop :=
  ∀ k : ℕ,∃ B : Y → ℝ,Integrable B μ ∧
    ∀ p y,‖iteratedFDeriv ℝ k (fun z : P => f z y) p‖≤B y

theorem dominatedParameterJets_derivative
    (f : P → Y → G) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (μ : Measure Y) (hB : DominatedParameterJets f μ) :
    DominatedParameterJets (parameterDerivative f) μ := by
  intro k
  obtain ⟨B,hBI,hBound⟩ := hB (k+1)
  refine ⟨B,hBI,fun p y => ?_⟩
  have he : (fun z : P => parameterDerivative f z y)=
      fderiv ℝ (fun z : P => f z y) :=
    funext (fun z => (parameterDerivative_hasFDerivAt f hf z y).fderiv.symm)
  rw [he,norm_iteratedFDeriv_fderiv]
  exact hBound p y

theorem dominated_parameter_integral_hasFDerivAt
    (f : P → Y → G) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (μ : Measure Y) (hB : DominatedParameterJets f μ) (p : P) :
    HasFDerivAt (fun z : P => ∫ y,f z y ∂μ)
      (∫ y,parameterDerivative f p y ∂μ) p := by
  obtain ⟨B0,hB0I,h0⟩ := hB 0
  obtain ⟨B1,hB1I,h1⟩ := hB 1
  have hA := (parameterDerivative_smooth f hf).continuous
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (F' := parameterDerivative f) (bound := B1) (μ := μ) (univ_mem)
  · exact .of_forall (fun z =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · apply hB0I.mono'
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    exact .of_forall (fun y => by
      change ‖f p y‖≤B0 y
      simpa only [norm_iteratedFDeriv_zero] using h0 p y)
  · exact (hA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall (fun y z _ => by
      rw [←(parameterDerivative_hasFDerivAt f hf z y).fderiv,
        ←norm_iteratedFDeriv_one]
      exact h1 z y)
  · exact hB1I
  · exact .of_forall (fun y z _ => parameterDerivative_hasFDerivAt f hf z y)

private theorem contDiff_dominated_parameter_integral_nat (k : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : P → Y → G) (hf : ContDiff ℝ ∞ (Function.uncurry f))
      (μ : Measure Y) (hB : DominatedParameterJets f μ),
      ContDiff ℝ k (fun p : P => ∫ y,f p y ∂μ) := by
  induction k with
  | zero =>
    intro G _ _ _ f hf μ hB
    obtain ⟨B0,hB0I,h0⟩ := hB 0
    apply contDiff_zero.mpr
    apply continuous_of_dominated
      (fun p => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p => .of_forall (fun y => by
        change ‖f p y‖≤B0 y
        simpa only [norm_iteratedFDeriv_zero] using h0 p y)) hB0I
    exact .of_forall (fun y =>
      hf.continuous.comp (continuous_id.prodMk continuous_const))
  | succ k ih =>
    intro G _ _ _ f hf μ hB
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun p => ∫ y,parameterDerivative f p y ∂μ,?_,?_⟩
    · exact ih (P →L[ℝ] G) (parameterDerivative f)
        (parameterDerivative_smooth f hf) μ (dominatedParameterJets_derivative f hf μ hB)
    · exact dominated_parameter_integral_hasFDerivAt f hf μ hB

theorem contDiff_dominated_parameter_integral
    (f : P → Y → G) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (μ : Measure Y) (hB : DominatedParameterJets f μ) :
    ContDiff ℝ ∞ (fun p : P => ∫ y,f p y ∂μ) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro k _
  exact contDiff_dominated_parameter_integral_nat k G f hf μ hB

end WeightedCalderon.CompactParameterIntegral
