module

public import NativeGradientAmplitude
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The actual maximum of the scalar component L-infinity amplitudes

Every scalar class is constructed by the genuine continuous coordinate
projection on the given vector L-infinity class. The amplitude is the ordinary
finite-Pi norm, hence the maximum of these actual scalar norms. We prove both
comparisons with the actual Euclidean vector amplitude and retain sqrt(n).
This is what allows coordinatewise contraction to imply contraction of the
chosen amplitude. No coordinate-class or essential-supremum certificate is input.

Reuse: pinned Apache-2.0 Mathlib continuous-linear Lp composition, L-infinity
norm, finite-Pi norm and Euclidean L2 norm identities; the true AE L-infinity
bound used in NativeGradientAmplitude by Codex AI.
New construction and finite-component assembly: Codex AI.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

/-- The actual scalar coordinate classes, constructed from Q rather than chosen
as an assumed representation. -/
def nativeMaximumComponentClasses (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) : Fin n → Lp ℝ ∞ μ :=
  fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL ∞ μ Q

/-- The ordinary finite-Pi norm is the genuine maximum of the scalar L-infinity
component norms; it is distinct from the Euclidean vector L-infinity norm. -/
def nativeMaximumComponentAmplitude (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) : ℝ :=
  ‖nativeMaximumComponentClasses μ Q‖

theorem native_maximum_component_classes_ae (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) (i : Fin n) :
    (nativeMaximumComponentClasses μ Q i : α → ℝ) =ᵐ[μ] fun x ↦ Q x i :=
  ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj (𝕜 := ℝ) i) Q

/-- The actual quotient norm bounds a representative almost everywhere. -/
theorem native_top_class_ae_norm_bound {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (Q : Lp E ∞ μ) :
    ∀ᵐ x ∂μ, ‖Q x‖ ≤ ‖Q‖ := by
  have hn : ‖Q‖ = lpNorm Q ∞ μ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  rw [hn]
  exact ae_le_lpNorm_exponent_top (Lp.memLp Q)

theorem native_maximum_component_scalar_norm_le (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) (i : Fin n) :
    ‖nativeMaximumComponentClasses μ Q i‖ ≤ nativeMaximumComponentAmplitude μ Q :=
  norm_le_pi_norm (nativeMaximumComponentClasses μ Q) i

theorem native_maximum_component_amplitude_le_vector (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    nativeMaximumComponentAmplitude μ Q ≤ ‖Q‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).2
  intro i
  apply Lp.norm_top_le_of_ae_bound (norm_nonneg Q)
  filter_upwards [native_maximum_component_classes_ae μ Q i,
    native_top_class_ae_norm_bound μ Q] with x hx hbound
  rw [hx]
  exact (PiLp.norm_apply_le (Q x) i).trans hbound

theorem native_maximum_component_pointwise_bound (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    ∀ᵐ x ∂μ, ‖Q x‖ ≤ Real.sqrt (n : ℝ) * nativeMaximumComponentAmplitude μ Q := by
  classical
  let C := nativeMaximumComponentClasses μ Q
  let M := nativeMaximumComponentAmplitude μ Q
  have hM : 0 ≤ M := norm_nonneg C
  have hr : 0 ≤ Real.sqrt (n : ℝ) * M :=
    mul_nonneg (Real.sqrt_nonneg _) hM
  have hrep : ∀ᵐ x ∂μ, ∀ i : Fin n, C i x = Q x i :=
    Filter.eventually_all.2 (fun i ↦ native_maximum_component_classes_ae μ Q i)
  have hc : ∀ᵐ x ∂μ, ∀ i : Fin n, ‖C i x‖ ≤ M := by
    apply Filter.eventually_all.2
    intro i
    exact (native_top_class_ae_norm_bound μ (C i)).mono
      (fun x hx ↦ hx.trans (native_maximum_component_scalar_norm_le μ Q i))
  filter_upwards [hrep,hc] with x hrepX hcX
  have hx (i : Fin n) : ‖Q x i‖ ≤ M := by
    rw [← hrepX i]
    exact hcX i
  have hs : ‖Q x‖^2 ≤ (n : ℝ) * M^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin n, M^2 := Finset.sum_le_sum (fun i _ ↦
        (sq_le_sq₀ (norm_nonneg _) hM).2 (hx i))
      _ = _ := by simp
  have hr2 : (Real.sqrt (n : ℝ) * M)^2 = (n : ℝ) * M^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) hr).1 (hs.trans_eq hr2.symm)

theorem native_vector_norm_le_sqrt_card_maximum_component (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    ‖Q‖ ≤ Real.sqrt (n : ℝ) * nativeMaximumComponentAmplitude μ Q :=
  Lp.norm_top_le_of_ae_bound
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (native_maximum_component_pointwise_bound μ Q)

theorem native_maximum_component_amplitude_eq_zero_iff (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    nativeMaximumComponentAmplitude μ Q = 0 ↔ Q = 0 := by
  constructor
  · intro hm
    have h := native_vector_norm_le_sqrt_card_maximum_component μ Q
    rw [hm, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg Q))
  · intro hq
    have h := native_maximum_component_amplitude_le_vector μ Q
    have hz : ‖Q‖ = 0 := by rw [hq, norm_zero]
    rw [hz] at h
    exact le_antisymm h (norm_nonneg _)

theorem native_maximum_component_amplitude_cases (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    (nativeMaximumComponentAmplitude μ Q = 0 ∧ Q = 0 ∧
      (Q : α → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] (fun _ ↦ 0)) ∨
      0 < nativeMaximumComponentAmplitude μ Q := by
  by_cases hm : nativeMaximumComponentAmplitude μ Q = 0
  · have hq := (native_maximum_component_amplitude_eq_zero_iff μ Q).mp hm
    refine Or.inl ⟨hm,hq,?_⟩
    rw [hq]
    exact Lp.coeFn_zero _ _ _
  · exact Or.inr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm))

/-- The complete actual coordinate construction, including both amplitude
comparisons, the genuine AE vector bound and the zero/nonzero alternative. -/
theorem exists_actual_native_maximum_component_amplitude (μ : Measure α)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    ∃ (C : Fin n → Lp ℝ ∞ μ) (M : ℝ),
      (∀ i, (C i : α → ℝ) =ᵐ[μ] fun x ↦ Q x i) ∧ M = ‖C‖ ∧
      0 ≤ M ∧ (∀ i, ‖C i‖ ≤ M) ∧ M ≤ ‖Q‖ ∧
      ‖Q‖ ≤ Real.sqrt (n : ℝ) * M ∧
      (∀ᵐ x ∂μ, ‖Q x‖ ≤ Real.sqrt (n : ℝ) * M) ∧
      ((M = 0 ∧ Q = 0 ∧
          (Q : α → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] (fun _ ↦ 0)) ∨ 0 < M) :=
  ⟨nativeMaximumComponentClasses μ Q,nativeMaximumComponentAmplitude μ Q,
    native_maximum_component_classes_ae μ Q,rfl,norm_nonneg _,
    native_maximum_component_scalar_norm_le μ Q,
    native_maximum_component_amplitude_le_vector μ Q,
    native_vector_norm_le_sqrt_card_maximum_component μ Q,
    native_maximum_component_pointwise_bound μ Q,
    native_maximum_component_amplitude_cases μ Q⟩


end WeightedCalderon.CriticalRegularity
