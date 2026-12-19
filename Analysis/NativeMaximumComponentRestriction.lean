module

public import NativeMaximumComponentAmplitude

/-!
# Actual restriction and contraction of the maximum-component amplitude

A genuine restricted vector infinity class is constructed from the true
MemLp graph under measure domination. Its representative and both vector
and maximum-component norm contractions are proved. A tighter actual
coordinate bound on the smaller measure gives the corresponding true
maximum-component contraction, without a representative or norm certificate.
Author: Codex AI; reuse Mathlib MemLp restriction,
actual scalar coordinate classes by Codex AI and native infinity bounds.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X : Type*} [MeasurableSpace X] {n : ℕ} {μ ν : Measure X}

def nativeRestrictedVectorClass (hνμ : ν ≤ μ) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    Lp (EuclideanSpace ℝ (Fin n)) ∞ ν :=
  ((Lp.memLp Q).mono_measure hνμ).toLp (Q : X → EuclideanSpace ℝ (Fin n))

theorem nativeRestrictedVectorClass_ae (hνμ : ν ≤ μ)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    (nativeRestrictedVectorClass hνμ Q : X → EuclideanSpace ℝ (Fin n)) =ᵐ[ν] Q :=
  ((Lp.memLp Q).mono_measure hνμ).coeFn_toLp

theorem native_maximum_component_amplitude_le_of_ae_components
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ i : Fin n,∀ᵐ x ∂μ,|Q x i| ≤ C) :
    nativeMaximumComponentAmplitude μ Q ≤ C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  apply Lp.norm_top_le_of_ae_bound hC
  filter_upwards [native_maximum_component_classes_ae μ Q i,hcap i] with x hx hbound
  rw [hx,Real.norm_eq_abs]
  exact hbound

theorem nativeRestrictedVectorClass_norm_le (hνμ : ν ≤ μ)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    ‖nativeRestrictedVectorClass hνμ Q‖ ≤ ‖Q‖ := by
  apply Lp.norm_top_le_of_ae_bound (norm_nonneg Q)
  filter_upwards [nativeRestrictedVectorClass_ae hνμ Q,
    (native_top_class_ae_norm_bound μ Q).filter_mono (ae_mono hνμ)] with x hx hbound
  rw [hx]
  exact hbound

theorem nativeRestrictedVectorClass_maximum_component_le (hνμ : ν ≤ μ)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) :
    nativeMaximumComponentAmplitude ν (nativeRestrictedVectorClass hνμ Q) ≤
      nativeMaximumComponentAmplitude μ Q := by
  apply native_maximum_component_amplitude_le_of_ae_components _ (norm_nonneg _)
  intro i
  have hscalar : ∀ᵐ x ∂μ,|Q x i| ≤ nativeMaximumComponentAmplitude μ Q := by
    filter_upwards [native_maximum_component_classes_ae μ Q i,
      native_top_class_ae_norm_bound μ (nativeMaximumComponentClasses μ Q i)] with x hx hc
    rw [← hx,← Real.norm_eq_abs]
    exact hc.trans (native_maximum_component_scalar_norm_le μ Q i)
  filter_upwards [nativeRestrictedVectorClass_ae hνμ Q,hscalar.filter_mono (ae_mono hνμ)] with x hx hc
  rw [hx]
  exact hc

theorem nativeRestrictedVectorClass_maximum_component_le_of_bound (hνμ : ν ≤ μ)
    (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ i : Fin n,∀ᵐ x ∂ν,|Q x i| ≤ C) :
    nativeMaximumComponentAmplitude ν (nativeRestrictedVectorClass hνμ Q) ≤ C := by
  apply native_maximum_component_amplitude_le_of_ae_components _ hC
  intro i
  filter_upwards [nativeRestrictedVectorClass_ae hνμ Q,hcap i] with x hx hc
  rw [hx]
  exact hc


end WeightedCalderon.CriticalRegularity
