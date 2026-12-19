module
public import MatrixSourceCutoffResolvent
public import H10CutoffGerms
public import ChartMatrixPairing

/-! True native coefficient-form locality under an outer cutoff equal to
one on the inner test window. Actual weak rows agree on that open plateau;
every inner cutoff test row vanishes elsewhere. No local PDE or higher
regularity is assumed in this algebraic identity. Reuse: attributed
PDEAtlas weak cutoff products and the proved H10 cutoff germ identities.
New proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω : Set (ℝ^n)}

 theorem native_cutoff_form_agrees_on_plateau
    (hΩ : IsOpen Ω) (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (ζ ρ : 𝓓((⊤ : Opens (ℝ^n)),ℝ))
    (W : Set (ℝ^n)) (hW : IsOpen W) (hζ : EqOn ζ.toFun (fun _ => 1) W)
    (hρ : tsupport ρ.toFun ⊆ W) (u v : H¹₀(Ω)) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffH10 hΩ ζ u) (cutoffH10 hΩ ρ v) =
      variableCoeffForm (multiplicationCoefficientOperator A) u (cutoffH10 hΩ ρ v) := by
  simp only [variableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplicationCoefficientOperator_apply_ae A i j (derivCoordCLM j (cutoffH10 hΩ ζ u)),
    multiplicationCoefficientOperator_apply_ae A i j (derivCoordCLM j u),
    cutoffH10_coordinate_eq_on_one_ae hΩ ζ W hW hζ u j,
    actual_cutoffH10_derivative_zero_off hΩ ρ v i] with x hc hu hg hz
  by_cases hx : x ∈ W
  · rw [hc,hu,hg hx]
  · have hn : x ∉ tsupport ρ.toFun := fun hs => hx (hρ hs)
    simp only [hz hn,inner_zero_right]

end WeightedCalderon.GreenSource
