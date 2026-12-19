module

public import WeakPiolaZeroDivergence
public import RelativeFluxPushforward

/-! Removing the positive exponential factor in the genuine weak equation. -/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ}

def ShiftedFluxTestPairings (p h : ℝ) (a : Fin n) (U : Set (Space n))
    (F : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x : Space n, ⟪F x, h • gradient φ x - ((p - 1) * φ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ) = 0

theorem waveAmplitudePower_contDiff (p h : ℝ) (hh : 0 < h) (a : Fin n) :
    ContDiff ℝ ∞ (waveAmplitudePower p h a) := by
  have hbase : ContDiff ℝ ∞ (waveAmplitude h a) := by
    convert! (((waveCoordinate a).contDiff.div_const h).exp).div_const h using 1
  exact hbase.rpow_const_of_ne (fun x => (waveAmplitude_pos h hh a x).ne')

theorem wavePower_quotient_test_identity (p h : ℝ) (hh : 0 < h) (a : Fin n)
    (F : Space n → Space n) (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Space n) :
    ⟪waveAmplitudePower p h a x • F x,
      gradient (fun y => φ y / waveAmplitudePower p h a y) x⟫_ℝ =
      h⁻¹ * ⟪F x, h • gradient φ x - ((p - 1) * φ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ := by
  have hc : waveAmplitudePower p h a x ≠ 0 := (Real.rpow_pos_of_pos (waveAmplitude_pos h hh a x) _).ne'
  have hci := (hasFDerivAt_inv hc).comp x (waveAmplitudePower_hasFDerivAt p h hh a x)
  have hd := (hφ.differentiable (by simp) x).hasFDerivAt.mul hci
  have heq : (fun y => φ y / waveAmplitudePower p h a y) =ᶠ[nhds x]
      fun y => φ y * (waveAmplitudePower p h a y)⁻¹ :=
    Filter.Eventually.of_forall (fun y => div_eq_mul_inv _ _)
  have hdq := hd.congr_of_eventuallyEq heq
  rw [real_inner_comm, inner_gradient_left, hdq.fderiv]
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    sub_apply, add_apply, smul_apply, map_smul, smul_eq_mul, waveCoordinate_apply,
    inner_sub_right, inner_smul_right, EuclideanSpace.inner_basisFun_real]
  have hi : ⟪F x, gradient φ x⟫_ℝ = fderiv ℝ φ x (F x) := by
    rw [real_inner_comm, inner_gradient_left]
  rw [hi]
  field_simp [hh.ne', hc]
  <;> ring

theorem testConditions_div_smooth_nonzero (U : Set (Space n)) (c φ : Space n → ℝ)
    (hc : ContDiff ℝ ∞ c) (hcn : ∀ x, c x ≠ 0) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun x => φ x / c x) ∧ HasCompactSupport (fun x => φ x / c x) ∧
      tsupport (fun x => φ x / c x) ⊆ U := by
  have heq : (fun x => φ x / c x) = fun x => (c x)⁻¹ * φ x := by funext x; ring
  refine ⟨hφ.div hc hcn, ?_, ?_⟩
  · rw [heq]
    exact hφc.mul_left
  · rw [heq]
    exact tsupport_mul_subset_right.trans hφU

theorem vanishing_waveWeightedFlux_iff_shifted (p h : ℝ) (hh : 0 < h) (a : Fin n)
    (U : Set (Space n)) (F : Space n → Space n) :
    VanishingFluxTestPairings U (fun x => waveAmplitudePower p h a x • F x) ↔
      ShiftedFluxTestPairings p h a U F := by
  let c := waveAmplitudePower p h a
  have hc : ContDiff ℝ ∞ c := waveAmplitudePower_contDiff p h hh a
  have hcn (x) : c x ≠ 0 := (Real.rpow_pos_of_pos (waveAmplitude_pos h hh a x) _).ne'
  constructor
  · intro hW φ hφ hφc hφU
    obtain ⟨hψ, hψc, hψU⟩ := testConditions_div_smooth_nonzero U c φ hc hcn hφ hφc hφU
    have hz := hW (fun x => φ x / c x) hψ hψc hψU
    have heq : (fun x => ⟪c x • F x, gradient (fun y => φ y / c y) x⟫_ℝ) =
        fun x => h⁻¹ * ⟪F x, h • gradient φ x - ((p - 1) * φ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ := by
      funext x
      exact wavePower_quotient_test_identity p h hh a F φ hφ x
    rw [heq, integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hh.ne')
  · intro hS ψ hψ hψc hψU
    let φ : Space n → ℝ := fun x => c x * ψ x
    have hφ : ContDiff ℝ ∞ φ := hc.mul hψ
    have hφc : HasCompactSupport φ := hψc.mul_left
    have hφU : tsupport φ ⊆ U := tsupport_mul_subset_right.trans hψU
    have hz := hS φ hφ hφc hφU
    have heq : (fun x => ⟪c x • F x, gradient (fun y => φ y / c y) x⟫_ℝ) =
        fun x => h⁻¹ * ⟪F x, h • gradient φ x - ((p - 1) * φ x) • EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ := by
      funext x
      exact wavePower_quotient_test_identity p h hh a F φ hφ x
    have hquot : (fun y => φ y / c y) = ψ := by
      funext y
      change c y * ψ y / c y = ψ y
      field_simp [hcn y]
    have hp := congrArg (fun G : Space n → ℝ => ∫ x, G x) heq
    rw [integral_const_mul, hz, mul_zero, hquot] at hp
    exact hp

end

end WeightedCalderon.Profile
