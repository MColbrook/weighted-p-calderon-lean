module
public import NonlinearDNEnergyVariation
public import SingularNonlinearDNEnergyVariation

/-! Actual LOCAL nonlinear-DN measurements along an affine boundary line
determine the literal reduced energies and both two-sided quadratic limits.
All boundary arguments lie in the genuine geometric fractional Banach
space Xp and equality is in its FULL continuous dual. Global equality of
the DN maps is not assumed. A later genuine C2,alpha boundary-neighborhood
bridge must supply the eventual line equality for EVERY smooth direction.
Codex AI; attributed actual nonlinear DN/energy
and superquadratic/singular two-sided variation proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory EllipticPdes
open scoped Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]

theorem nonlinearBoundaryEnergy_affine_line_eq_of_eventual_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ₁ γ₂ : Space (m+1) → ℝ)
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (F H : BoundaryData D p)
    (hDN : ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ₁ hγ₁ (F+t • H)=
        nonlinearDN D hn hp γ₂ hγ₂ (F+t • H)) :
    nonlinearDN D hn hp γ₁ hγ₁ F=nonlinearDN D hn hp γ₂ hγ₂ F ∧
      (fun t : ℝ => nonlinearBoundaryEnergy D hn hp γ₁ hγ₁ (F+t • H)) =ᶠ[𝓝 0]
        (fun t : ℝ => nonlinearBoundaryEnergy D hn hp γ₂ hγ₂ (F+t • H)) := by
  have hZero : nonlinearDN D hn hp γ₁ hγ₁ F=nonlinearDN D hn hp γ₂ hγ₂ F := by
    have h := hDN.self_of_nhds
    simpa only [zero_smul,add_zero] using h
  refine ⟨hZero,hDN.mono ?_⟩
  intro t ht
  dsimp only [nonlinearBoundaryEnergy]
  rw [ht]

theorem superquadraticBoundaryQ_eq_of_eventual_affine_line_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2<p)
    {γ₁ γ₂ u₁ u₂ : Space (m+1) → ℝ}
    {g₁ g₂ : Space (m+1) → Space (m+1)}
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (hu₁ : IsWeakSolution D.carrier p γ₁ u₁ g₁)
    (hu₂ : IsWeakSolution D.carrier p γ₂ u₂ g₂)
    (F H : BoundaryData D p)
    (hF₁ : geometricTrace D hu₁.2.1=boundaryValue D F)
    (hF₂ : geometricTrace D hu₂.2.1=boundaryValue D F)
    (hDN : ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hu₁.1 γ₁ hγ₁ (F+t • H)=
        nonlinearDN D hn hu₂.1 γ₂ hγ₂ (F+t • H)) :
    superquadraticBoundaryQ D hp hγ₁ hu₁ H=
      superquadraticBoundaryQ D hp hγ₂ hu₂ H := by
  obtain ⟨hDN0,hEnergy⟩ :=
    nonlinearBoundaryEnergy_affine_line_eq_of_eventual_nonlinearDN_eq
      D hn hu₁.1 γ₁ γ₂ hγ₁ hγ₂ F H hDN
  have hlim₁ := tendsto_nonlinearDN_boundary_energy_second_variation D hn hp hγ₁ hu₁ F H hF₁
  have hlim₂ := tendsto_nonlinearDN_boundary_energy_second_variation D hn hp hγ₂ hu₂ F H hF₂
  have hQuotient : (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hu₁.1 γ₁ hγ₁ (F+t • H)-
        nonlinearBoundaryEnergy D hn hu₁.1 γ₁ hγ₁ F-
          t*nonlinearDN D hn hu₁.1 γ₁ hγ₁ F H)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hu₂.1 γ₂ hγ₂ (F+t • H)-
        nonlinearBoundaryEnergy D hn hu₂.1 γ₂ hγ₂ F-
          t*nonlinearDN D hn hu₂.1 γ₂ hγ₂ F H)) := by
    filter_upwards [hEnergy.filter_mono nhdsWithin_le_nhds] with t ht
    dsimp only [nonlinearBoundaryEnergy] at *
    rw [ht,hDN0]
  exact tendsto_nhds_unique (hlim₁.congr' hQuotient) hlim₂

theorem singularReducedQuadraticCost_eq_of_eventual_affine_line_nonlinearDN_eq
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    {γ₁ γ₂ u₁ u₂ H : Space (m+1) → ℝ}
    {g₁ g₂ h : Space (m+1) → Space (m+1)}
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (hu₁ : IsWeakSolution D.carrier p γ₁ u₁ g₁)
    (hu₂ : IsWeakSolution D.carrier p γ₂ u₂ g₂)
    (hH : MemW1p D.carrier p H h) (F Φ : BoundaryData D p)
    (hF₁ : geometricTrace D hu₁.2.1=boundaryValue D F)
    (hF₂ : geometricTrace D hu₂.2.1=boundaryValue D F)
    (hΦ : geometricTrace D hH=boundaryValue D Φ)
    (δ₁ δ₂ M : ℝ) (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂) (hM : 0<M)
    (hhbound : ∀ᵐ x ∂domainMeasure D.carrier,‖h x‖≤M)
    (hWindow₁ : ∀ᵐ x ∂domainMeasure D.carrier,h x=0 ∨ δ₁≤‖g₁ x‖)
    (hWindow₂ : ∀ᵐ x ∂domainMeasure D.carrier,h x=0 ∨ δ₂≤‖g₂ x‖)
    (hDN : ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ₁ hγ₁ (F+t • Φ)=
        nonlinearDN D hn hp γ₂ hγ₂ (F+t • Φ)) :
    SingularRecovery.reducedQuadraticCost γ₁ g₁ (hH.gradient_memLp.toLp h)=
      SingularRecovery.reducedQuadraticCost γ₂ g₂ (hH.gradient_memLp.toLp h) := by
  obtain ⟨hDN0,hEnergy⟩ :=
    nonlinearBoundaryEnergy_affine_line_eq_of_eventual_nonlinearDN_eq
      D hn hp γ₁ γ₂ hγ₁ hγ₂ F Φ hDN
  have hlim₁ := (tendsto_nonlinearDN_boundary_energy_second_variation_singular
    D hn hp hp2 hγ₁ hu₁ hH F Φ hF₁ hΦ δ₁ M hδ₁ hM hhbound hWindow₁).2
  have hlim₂ := (tendsto_nonlinearDN_boundary_energy_second_variation_singular
    D hn hp hp2 hγ₂ hu₂ hH F Φ hF₂ hΦ δ₂ M hδ₂ hM hhbound hWindow₂).2
  have hQuotient : (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hp γ₁ hγ₁ (F+t • Φ)-
        nonlinearBoundaryEnergy D hn hp γ₁ hγ₁ F-
          t*nonlinearDN D hn hp γ₁ hγ₁ F Φ)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ => (2/t^2)*
      (nonlinearBoundaryEnergy D hn hp γ₂ hγ₂ (F+t • Φ)-
        nonlinearBoundaryEnergy D hn hp γ₂ hγ₂ F-
          t*nonlinearDN D hn hp γ₂ hγ₂ F Φ)) := by
    filter_upwards [hEnergy.filter_mono nhdsWithin_le_nhds] with t ht
    dsimp only [nonlinearBoundaryEnergy] at *
    rw [ht,hDN0]
  exact tendsto_nhds_unique (hlim₁.congr' hQuotient) hlim₂

end WeightedCalderon.WeakProblem
