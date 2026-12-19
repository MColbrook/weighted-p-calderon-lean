module

public import ReducedEnergyLimit
public import EnergySecondVariation
public import WeakLinearOperations

/-!
# Actual weak-solution energy and the Sobolev reduced remainder

The solution is an actual distributional weak solution in the actual
perturbed quotient-trace class. The exact reduced-cost identity uses both
directions of the genuine zero-trace graph bridge and actual nonlinear
energy minimality. No minimum identity or PDE differentiability is an
assumed field.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

omit [NeZero n] [Fact (1 ≤ ENNReal.ofReal p)] in
theorem shiftedSecondEnergyGap_congr_ae (γ : Space n → ℝ)
    (g G H : Space n → Space n) (t : ℝ) (hGH : G =ᵐ[domainMeasure Ω] H) :
    shiftedSecondEnergyGap Ω p γ g G t = shiftedSecondEnergyGap Ω p γ g H t := by
  have he : energy Ω p γ G = energy Ω p γ H := by
    rw [energy_eq_integral_energyDensity, energy_eq_integral_energyDensity]
    apply integral_congr_ae
    filter_upwards [hGH] with x hx
    rw [hx]
  have hd : dnPairing Ω p γ g G = dnPairing Ω p γ g H := by
    unfold dnPairing
    apply integral_congr_ae
    filter_upwards [hGH] with x hx
    simp only [fluxPairDensity, hx]
  simp only [shiftedSecondEnergyGap, he, hd]

theorem graph_competitorCost_eq_shiftedGap (C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω))
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) (t : ℝ) :
    Recovery.competitorCost γ g (hh.toLp h) U t =
      shiftedSecondEnergyGap Ω p γ g (fun x => g x + t • (h x + graphGradient U x)) t := by
  have hsum : MemLp (fun x => h x + graphGradient U x) (ENNReal.ofReal p) (domainMeasure Ω) :=
    hh.add (graph_memW1p hp U).gradient_memLp
  have hAE : ((hh.toLp h : Lp (Space n) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n)))) +
      DirichletGraph.vectorGradient U :
      Lp (Space n) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n)))) =ᵐ[domainMeasure Ω]
      (fun x => h x + graphGradient U x) := by
    filter_upwards [Lp.coeFn_add
      (hh.toLp h : Lp (Space n) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))))
      (DirichletGraph.vectorGradient U), hh.coeFn_toLp]
      with x hx hhx
    simp only [Pi.add_apply] at hx
    rw [hx]
    convert! congrArg (fun z : Space n => z + graphGradient U x) hhx using 1
  calc
    _ = ∫ x, secondRemainder p (γ x) t (g x) (h x + graphGradient U x) ∂domainMeasure Ω := by
      unfold Recovery.competitorCost
      apply integral_congr_ae
      filter_upwards [hAE] with x hx
      rw [hx]
    _ = secondEnergyRemainder Ω p γ g (fun x => h x + graphGradient U x) t :=
      (secondEnergyRemainder_eq_integral Ω p C hp hC γ g _ hγm hγb hg hsum t).2.symm
    _ = _ := (shiftedSecondEnergyGap_eq_secondEnergyRemainder Ω p C hp hC γ g _ hγm hγb hg hsum t).symm

/-- Exact equality of the actual weak-solution remainder minimum and the
literal infimum over actual zero-trace Sobolev graphs. -/
theorem reducedRemainderCost_eq_shiftedGap_of_solution {C t : ℝ}
    {γ u U H : Space n → ℝ} {g G h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hU : IsWeakSolution Ω p γ U G)
    (hH : MemW1p Ω p H h)
    (htrace : SameTrace Ω p U (fun x => u x + t * H x) G (fun x => g x + t • h x))
    (ht : t ≠ 0) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) :
    Recovery.reducedRemainderCost γ g (hH.gradient_memLp.toLp h) t =
      shiftedSecondEnergyGap Ω p γ g G t := by
  have hγnonneg : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ γ x := hγpos.mono (fun _ hx => hx.le)
  have hlift : MemW1p Ω p (fun x => u x + t * H x) (fun x => g x + t • h x) :=
    hu.2.1.add (scale_memW1p t hH)
  obtain ⟨W₀, _, hW₀g⟩ := hasZeroTrace_exists_graph hu.1 (hU.2.1.sub hlift) htrace
  let W := t⁻¹ • W₀
  have hWg : graphGradient W =ᵐ[domainMeasure Ω]
      (fun x => t⁻¹ • (G x - (g x + t • h x))) := by
    change (DirichletGraph.vectorGradient (t⁻¹ • W₀) : Space n → Space n) =ᵐ[domainMeasure Ω] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul t⁻¹ (DirichletGraph.vectorGradient W₀), hW₀g] with x hx hWx
    simp only [Pi.smul_apply] at hx
    rw [hx]
    change t⁻¹ • graphGradient W₀ x = t⁻¹ • (G x - (g x + t • h x))
    rw [hWx]
  have hGae : (fun x => g x + t • (h x + graphGradient W x)) =ᵐ[domainMeasure Ω] G := by
    filter_upwards [hWg] with x hx
    rw [hx, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  have hcostW : Recovery.competitorCost γ g (hH.gradient_memLp.toLp h) W t =
      shiftedSecondEnergyGap Ω p γ g G t :=
    (graph_competitorCost_eq_shiftedGap C hu.1 hC γ g h hγm hγb hu.2.1.gradient_memLp
      hH.gradient_memLp W t).trans (shiftedSecondEnergyGap_congr_ae γ g _ G t hGae)
  apply le_antisymm
  · exact (Recovery.reducedRemainderCost_le hu.1 γ g hγnonneg (hH.gradient_memLp.toLp h) W t).trans hcostW.le
  · apply le_ciInf
    intro V
    have hV : MemW1p Ω p (fun x => u x + t * (H x + graphValue V x))
        (fun x => g x + t • (h x + graphGradient V x)) :=
      hu.2.1.add (scale_memW1p t (hH.add (graph_memW1p hu.1 V)))
    have hVtrace := sameTrace_of_same_extension hu.1 hV hU.2.1 hlift
      (sameTrace_add_scaled_graph hu.1 t u H g h V) htrace
    have hmin := shiftedSecondEnergyGap_minimal hu hU hV hVtrace hC hγm hγb hγpos t
    rw [← graph_competitorCost_eq_shiftedGap C hu.1 hC γ g h hγm hγb hu.2.1.gradient_memLp
      hH.gradient_memLp V t] at hmin
    exact hmin

/-- The literal normalised energy difference of the actual weak solutions,
with the actual DN pairing in the prescribed trace direction. -/
def boundaryEnergyRemainder (γ : Space n → ℝ) (g G h : Space n → Space n) (t : ℝ) : ℝ :=
  (2 / t ^ 2) * (energy Ω p γ G - energy Ω p γ g - t * dnPairing Ω p γ g h)

omit [NeZero n] [Fact (1 ≤ ENNReal.ofReal p)] in
theorem dnPairing_affine (C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (γ : Space n → ℝ) (g h : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hg : MemLp g (ENNReal.ofReal p) (domainMeasure Ω))
    (hh : MemLp h (ENNReal.ofReal p) (domainMeasure Ω)) (t : ℝ) :
    dnPairing Ω p γ g (fun x => g x + t • h x) =
      dnPairing Ω p γ g g + t * dnPairing Ω p γ g h := by
  have hig := fluxPairDensity_integrable Ω p C hp hC γ g g hγm hγb hg hg
  have hih := fluxPairDensity_integrable Ω p C hp hC γ g h hγm hγb hg hh
  have hscale : fluxPairDensity p γ g (fun x => t • h x) =
      fun x => t * fluxPairDensity p γ g h x := by
    funext x
    simp only [fluxPairDensity, inner_smul_right]
    ring
  have hit : Integrable (fluxPairDensity p γ g (fun x => t • h x)) (domainMeasure Ω) := by
    rw [hscale]
    exact hih.const_mul t
  have hadd := dnPairing_add Ω p γ g g (fun x => t • h x) hig hit
  rw [dnPairing_smul] at hadd
  exact hadd

theorem boundaryEnergyRemainder_eq_reduced_of_solution {C t : ℝ}
    {γ u U H : Space n → ℝ} {g G h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hU : IsWeakSolution Ω p γ U G)
    (hH : MemW1p Ω p H h)
    (htrace : SameTrace Ω p U (fun x => u x + t * H x) G (fun x => g x + t • h x))
    (ht : t ≠ 0) (hC : 0 ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x) :
    boundaryEnergyRemainder (Ω := Ω) (p := p) γ g G h t =
      Recovery.reducedRemainderCost γ g (hH.gradient_memLp.toLp h) t := by
  have hlift := hu.2.1.add (scale_memW1p t hH)
  have hDN := (dnPairing_extension_independent_of_boundedWeight hu hU.2.1 hlift htrace hC hγm hγb).trans
    (dnPairing_affine C hu.1 hC γ g h hγm hγb hu.2.1.gradient_memLp hH.gradient_memLp t)
  have hgap : shiftedSecondEnergyGap Ω p γ g G t = boundaryEnergyRemainder (Ω := Ω) (p := p) γ g G h t := by
    unfold shiftedSecondEnergyGap boundaryEnergyRemainder
    rw [hDN]
    congr 1
    ring
  exact hgap.symm.trans (reducedRemainderCost_eq_shiftedGap_of_solution hu hU hH htrace ht hC hγm hγb hγpos).symm

/-- Actual two-sided reduced boundary-energy variation for any actual weak
solution family in the affine quotient-trace class. Family existence is
supplied by the separately proved forward problem. -/
theorem tendsto_boundaryEnergyRemainder_superquadratic [IsFiniteMeasure (domainMeasure Ω)]
    (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (γ : Space n → ℝ)
    {u H : Space n → ℝ} {g h : Space n → Space n}
    (hu : IsWeakSolution Ω p γ u g) (hH : MemW1p Ω p H h)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγhi : ∀ᵐ x ∂domainMeasure Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂domainMeasure Ω, 0 < γ x)
    (U : ℝ → Space n → ℝ) (G : ℝ → Space n → Space n)
    (hU : ∀ t, IsWeakSolution Ω p γ (U t) (G t))
    (htrace : ∀ t, SameTrace Ω p (U t) (fun x => u x + t * H x) (G t) (fun x => g x + t • h x)) :
    Tendsto (fun t => boundaryEnergyRemainder (Ω := Ω) (p := p) γ g (G t) h t) (𝓝[≠] 0)
      (𝓝 (‖WeightedCompletion.affineMinimizerMap C hp hC γ g hγm
        (hγpos.mono (fun _ hx => hx.le)) hγhi hu.2.1.gradient_memLp (hH.gradient_memLp.toLp h)‖ ^ 2)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (Space n))) := by
    change IsFiniteMeasure (domainMeasure Ω)
    infer_instance
  have hγnonneg : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ γ x := hγpos.mono (fun _ hx => hx.le)
  have hγb : ∀ᵐ x ∂domainMeasure Ω, |γ x| ≤ C := by
    filter_upwards [hγnonneg, hγhi] with x hx hxC
    rwa [abs_of_nonneg hx]
  have hlim := Recovery.tendsto_reducedRemainderCost C hp hC γ g hγm hγnonneg hγhi hγpos
    hu.2.1.gradient_memLp (hH.gradient_memLp.toLp h)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (boundaryEnergyRemainder_eq_reduced_of_solution hu (hU t) hH (htrace t) ht hC hγm hγb hγpos).symm

end WeightedCalderon.WeakProblem

end
