module

public import NativeH1FluxDifferentiation

/-!
# Actual a.e. flux agreement preserves the local distributional equation

The true compact derivative tests vanish outside the domain. Actual
restricted a.e. equality therefore suffices for equality of their ambient
integrals. No pointwise equation or differentiability premise is added.
Reuse: actual support/restriction formula and Mathlib integral congruence.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set SobolevSpace PDE
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem hasZeroWeakDivergenceOn_congr_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Q R : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : HasZeroWeakDivergenceOn Ω Q)
    (hQR : ∀ i,Q i =ᵐ[domainMeasure n Ω] R i) :
    HasZeroWeakDivergenceOn Ω R := by
  intro φ
  rw [← hQ φ]
  apply Finset.sum_congr rfl
  intro i _
  rw [← native_flux_test_integral_eq_restriction,← native_flux_test_integral_eq_restriction]
  apply integral_congr_ae
  filter_upwards [hQR i] with x hx
  rw [hx]


end WeightedCalderon.CriticalRegularity
