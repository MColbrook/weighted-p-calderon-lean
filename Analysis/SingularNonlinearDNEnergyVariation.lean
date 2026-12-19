module

public import SingularBoundaryEnergyVariation
public import GeometricTraceLinear
public import NonlinearDNEnergyVariation

/-!
# Actual nonlinear DN energy limit for singular regular lifts

The formula uses the genuine geometric fractional boundary elements and the
actual nonlinear DN map. The actual Sobolev lift has bounded gradient supported
where the actual background is bounded away from zero. The finite-energy
quadratic minimum and the complete two-sided energy limit are conclusions.
The manuscript's H₀¹ identification and fixed-background nonlinear regularity
are not asserted by this module.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical actual nonlinear DN map determines the literal singular
finite-quadratic-energy minimum along every actual bounded regular lift. -/
theorem tendsto_nonlinearDN_boundary_energy_second_variation_singular
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    {γ u H : Space (m + 1) → ℝ} {g h : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (hH : MemW1p D.carrier p H h) (F Φ : BoundaryData D p)
    (hF : geometricTrace D hu.2.1 = boundaryValue D F)
    (hΦ : geometricTrace D hH = boundaryValue D Φ)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hhbound : ∀ᵐ x ∂domainMeasure D.carrier, ‖h x‖ ≤ M)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier, h x = 0 ∨ δ ≤ ‖g x‖) :
    (∃ V : W1p0 (ENNReal.ofReal p) (volume : Measure (Space (m + 1))) D.carrier,
      SingularRecovery.IsAdmissible γ g (hH.gradient_memLp.toLp h) V ∧
      SingularRecovery.quadraticCost γ g (hH.gradient_memLp.toLp h) V =
        SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h)) ∧
    Tendsto (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hp γ hγ (F + t • Φ) -
        nonlinearBoundaryEnergy D hn hp γ hγ F - t * nonlinearDN D hn hp γ hγ F Φ))
      (𝓝[≠] 0) (𝓝 (SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h))) := by
  obtain ⟨V, U, G, hV, hmin, hfamily, hlim⟩ :=
    exists_singular_boundaryEnergyRemainder_limit_of_smoothWeight D hn hp hp2 γ hγ hu hH δ M hδ hM hhbound hwindow
  refine ⟨⟨V, hV, hmin⟩, ?_⟩
  let hweak : ∀ t, IsWeakSolution D.carrier p γ (U t) (G t) := fun t => (hfamily t).1
  have hliftTrace (t : ℝ) :
      geometricTrace D (hu.2.1.add (scale_memW1p t hH)) = boundaryValue D (F + t • Φ) := by
    calc
      _ = geometricTrace D hu.2.1 + t • geometricTrace D hH := by
        rw [geometricTrace_add D hu.2.1 (scale_memW1p t hH), geometricTrace_scale D t hH]
      _ = boundaryValue D F + t • boundaryValue D Φ := by rw [hF, hΦ]
      _ = _ := by rw [map_add, map_smul]
  have hphysical (t : ℝ) : geometricTrace D (hweak t).2.1 = boundaryValue D (F + t • Φ) :=
    ((geometricTrace_eq_iff_sameTrace D (hweak t).2.1 (hu.2.1.add (scale_memW1p t hH))).mpr
      (hfamily t).2).trans (hliftTrace t)
  have hpair : nonlinearDN D hn hp γ hγ F Φ = dnPairing D.carrier p γ g h :=
    nonlinearDN_apply D hn hp hγ hu F hF Φ hH hΦ
  have heq : (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hp γ hγ (F + t • Φ) -
        nonlinearBoundaryEnergy D hn hp γ hγ F - t * nonlinearDN D hn hp γ hγ F Φ)) =
      (fun t : ℝ => boundaryEnergyRemainder (Ω := D.carrier) (p := p) γ g (G t) h t) := by
    funext t
    unfold nonlinearBoundaryEnergy
    rw [← (energy_from_nonlinearDN D hn hp hγ (hweak t) (F + t • Φ) (hphysical t)).2,
      ← (energy_from_nonlinearDN D hn hp hγ hu F hF).2, hpair]
    rfl
  rwa [heq]

end WeightedCalderon.WeakProblem

end
