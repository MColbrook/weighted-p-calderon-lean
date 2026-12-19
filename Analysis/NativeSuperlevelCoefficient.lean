module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.TruncatedTesting

/-!
# Actual superlevel tests permit changing coefficients off their support

The genuine Sobolev positive-part derivative vanishes outside its positive
set. Consequently the native principal form against its positive part is
unchanged when coefficients agree on that set. Actual full weak solutions
therefore give the literal superlevel cutoff equation for coefficients
changed elsewhere. This does not claim that the truncation satisfies the
full original weak equation against arbitrary tests.
Reuse: PDEAtlas Team Apache-2.0 positive-part chain rule and native forms.
Author of the new coefficient-transfer identity: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem native_posPart_form_eq_of_superlevel_coefficient_eq {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM u x → A i j x=B i j x)
    (v : Wkp0SpaceOn n 1 2 Ω) :
    let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part u
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v := by
  let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part u
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v =
    interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v
  simp only [interiorVariableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hmatch i j,
    lipschitzCompositionOn_posPart_derivative_ae u j,
    multiplicationCoefficientOperator_apply_ae A i j (wkpCoordinateCLM (singleDerivIndex n j) T),
    multiplicationCoefficientOperator_apply_ae B i j (wkpCoordinateCLM (singleDerivIndex n j) T)]
      with x hx hT hA hB
  change wkpCoordinateCLM (singleDerivIndex n j) T x =
    (if 0 < wkpBaseCoordinateCLM u x then wkpCoordinateCLM (singleDerivIndex n j) u x else 0) at hT
  by_cases hp : 0 < wkpBaseCoordinateCLM u x
  · rw [hA,hB,hx hp]
  · rw [ite_eq_right hp] at hT
    rw [hA,hB,hT,mul_zero,mul_zero]

theorem native_superlevel_cutoff_equation_of_coefficient_change {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    [IsFiniteMeasure (domainMeasure n Ω)]
    (A B : Fin n → Fin n → DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hu : IsInteriorWeakDivergenceSolution A f u) (k : ℝ)
    (hmatch : ∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
      0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    let T := lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)
    let v := cutoffH1ToH10 hΩ.isOpen η hη T
    interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v = loadFunctional f v := by
  dsimp only
  rw [← native_posPart_form_eq_of_superlevel_coefficient_eq A B (u-wkpConstant k) hmatch]
  exact hu.superlevel_cutoff_equation A f u k η hη


end WeightedCalderon.CriticalRegularity
