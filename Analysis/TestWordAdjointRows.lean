module

public import FullCoefficientTestAdjoint
public import NativeFormalAdjoint
public import LocalTestDuality

/-!
# Native adjoint rows equal the actual compact-test adjoint classes

The true derivative-word test maps and the existing actual restricted L2
jet maps identify every adjoint term. The zeroth coefficient uses its
constructed actual L-infinity jet rows. This reuses the native coefficient
product identity of the separate statement-review agent, and the attributed
PDEAtlas/Mathlib graph and integration foundations, without a new trust rule.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

def compactTestWord : List (Fin n) → Module.End ℝ (SmoothTest Ω)
  | [] => LinearMap.id
  | i :: β => (coordinateTestDerivative i).comp (compactTestWord β)

theorem compactTestWord_apply_eq_atlas (β : List (Fin n)) (φ : SmoothTest Ω) :
    (compactTestWord β φ : Space n → ℝ) = PDE.iteratedPartialDeriv β (φ : Space n → ℝ) := by
  induction β with
  | nil => rfl
  | cons i β ih =>
    change (coordinateTestDerivative i (compactTestWord β φ) : Space n → ℝ) = _
    rw [coordinateTestDerivative_eq_atlas, ih]
    rfl

theorem domainJetRow_coefficient_eq_localTest_word (β : List (Fin n))
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (φ : SmoothTest Ω) :
    domainJetRow (Ω : Set (Space n)) β
      (coefficientMultiplierLinear f (hf.of_le (by exact_mod_cast le_top)) (asNativeFullTest φ)) =
        localTestL2 (compactTestWord β (multiplier f hf φ)) := by
  apply Lp.ext
  filter_upwards [domainJetRow_ae (Ω := (Ω : Set (Space n))) β
    (coefficientMultiplierLinear f (hf.of_le (by exact_mod_cast le_top)) (asNativeFullTest φ)),
    localTestL2_coe_ae (compactTestWord β (multiplier f hf φ))] with x hx hy
  rw [hx, hy]
  simpa only [coefficientMultiplierLinear, asNativeFullTest, multiplier_apply] using!
    (congrFun (compactTestWord_apply_eq_atlas β (multiplier f hf φ)) x).symm

set_option maxHeartbeats 1500000 in
theorem nativeFormalAdjointRow_eq_fullCoefficientTestAdjoint (h : ℝ)
    (F : FullLinearCoefficientIndex n → Space n → ℝ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ)
    (hJ : ∀ t β, (J t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β (F t)) (φ : SmoothTest Ω) :
    nativeFormalAdjointRow (Ω := (Ω : Set (Space n))) h
      (fun i j => F (.inr (.inr (i,j))))
      (fun i j => (hF _).of_le (by exact_mod_cast le_top))
      (fun j => F (.inr (.inl j)))
      (fun j => (hF _).of_le (by exact_mod_cast le_top))
      (restrictDerivLp (subset_univ (Ω : Set (Space n))) (J (.inl ()) [])) (asNativeFullTest φ) =
        localTestL2 (fullCoefficientTestAdjoint h F hF φ) := by
  have hz := domainJetRow_coefficient_base (Ω := (Ω : Set (Space n))) Ω.isOpen.measurableSet
    (F (.inl ())) ((hF _).of_le (by exact_mod_cast le_top)) (J (.inl ())) (hJ (.inl ())) (asNativeFullTest φ)
  unfold nativeFormalAdjointRow
  rw [← hz]
  have h0 := domainJetRow_coefficient_eq_localTest_word (Ω := Ω) [] (F (.inl ())) (hF _) φ
  have h1 (i : Fin n) := domainJetRow_coefficient_eq_localTest_word (Ω := Ω) [i] (F (.inr (.inl i))) (hF _) φ
  have h2 (i j : Fin n) := domainJetRow_coefficient_eq_localTest_word (Ω := Ω) [j,i] (F (.inr (.inr (i,j)))) (hF _) φ
  simp_rw [h0, h1, h2]
  simp only [fullCoefficientTestAdjoint, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_add, map_sub, map_sum,
    map_smul, compactTestWord, LinearMap.id_apply]


end WeightedCalderon.Profile
