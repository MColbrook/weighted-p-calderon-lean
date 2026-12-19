module

public import EnergyMinimization
public import WeightedMeasure
public import EllipticPdes.SobolevP.PLaplacian

/-!
# Actual first variation of the coefficient-weighted integral energy

The derivative is derived using the genuine coefficient-weighted measure
and the pinned upstream theorem
`EllipticPdes.PLap.hasDerivAt_integral_norm_rpow`, which proves
differentiation under the actual integral for every real p>1, including
zero vectors. Attribution: Alejandro Soto Franco, EllipticPDE commit
216a5e796a8296878a5fe70b9bb4cfa4d0ea6538, Apache-2.0.

The theorem identifies the actual directional derivative of Φγ with its
actual nonlinear flux pairing. It does not assume a solution-map derivative.
Author of this bridge: Codex AI.
-/

@[expose] public section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

noncomputable section

/-- Actual directional differentiation of the weighted Sobolev energy.
The coefficient may vanish; a bounded measurable nonnegative weight
suffices, and all critical gradients are included. -/
theorem hasDerivAt_energy_line_zero {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p C : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγnonneg : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ γ x)
    (hγb : ∀ᵐ x ∂domainMeasure Ω, γ x ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) :
    HasDerivAt (fun t : ℝ => energy Ω p γ (fun x => g x + t • h x))
      (dnPairing Ω p γ g h) 0 := by
  let ν := WeightedLp.weightMeasure (domainMeasure Ω) γ
  have hν : ν ≤ ENNReal.ofReal C • domainMeasure Ω := WeightedLp.weightMeasure_le _ _ _ hγb
  have hgν : MemLp g (ENNReal.ofReal p) ν := hg.of_measure_le_smul ENNReal.ofReal_ne_top hν
  have hhν : MemLp h (ENNReal.ofReal p) ν := hh.of_measure_le_smul ENNReal.ofReal_ne_top hν
  have hd := (EllipticPdes.PLap.hasDerivAt_integral_norm_rpow hp hgν hhν).const_mul (1 / p)
  have hline : (fun t : ℝ => (1 / p) * ∫ x, ‖g x + t • h x‖ ^ p ∂ν) =
      fun t => energy Ω p γ (fun x => g x + t • h x) := by
    funext t
    rw [WeightedLp.integral_weightMeasure (domainMeasure Ω) γ _ hγm hγnonneg]
    rfl
  have hpair : (∫ x, ‖g x‖ ^ (p - 2) * ⟪g x, h x⟫_ℝ ∂ν) =
      dnPairing Ω p γ g h := by
    rw [WeightedLp.integral_weightMeasure (domainMeasure Ω) γ _ hγm hγnonneg]
    unfold dnPairing
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold fluxPairDensity
      ring
  rw [hline, hpair] at hd
  convert! hd using 1
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  field_simp [hp0]

end

end WeightedCalderon.WeakProblem
