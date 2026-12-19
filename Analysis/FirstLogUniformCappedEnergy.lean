module
public import CappedOriginalUniformEnergy

/-! Uniform actual variational initial energy under a bound only on |b| in Ω.
The datum graph and explicit energy budget are selected BEFORE every coefficient.
Reuse: CappedSmoothDatum, CappedWeightedWeak and CappedUniformMinimizerEnergy.
Only the first-log magnitude budget enters; no derivative or ambient bound.
Direct attributed refactoring of the explicit minimizer-energy proof; Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_first_log_uniform_capped_weak_Dirichlet_energy {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 : ℝ) (hJ0 : 0 ≤ J0) :
    ∃ (H : WkpSpaceOn n 1 2 (D.carrier : Set (Space n))) (E : ℝ),
      0 ≤ E ∧
      (wkpBaseCoordinateCLM H : Space n → ℝ)=ᵐ[domainMeasure n D.carrier] f0 ∧
      (wkpGradientCLM H : Space n → Space n)=ᵐ[domainMeasure n D.carrier] gradient f0 ∧
      ∀ b : Space n → ℝ,ContDiff ℝ ∞ b →
      (∀ x ∈ D.carrier,|b x| ≤ J0) →
      ∀ ε : ℝ,0 < ε → ε ≤ 1 → ∀ L : ℝ,1 ≤ L →
      ∃ U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)),
        U-H ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2)
          (Ω := (D.carrier : Set (Space n))) ∧
        (∀ Z : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
          Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
            (domainMeasure n D.carrier) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
            ∂domainMeasure n D.carrier)=0) ∧
        Integrable (nativeCappedRelativeSize p ε L U) (domainMeasure n D.carrier) ∧
        (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n D.carrier) ≤ E := by
  obtain ⟨H,B,hB,hbase,hgrad,hH⟩ :=
    exists_native_H1_smooth_prescribed_datum D.carrier.isOpen D.bounded f0 hf0
  letI : IsFiniteMeasure (domainMeasure n D.carrier) := ⟨by
    change volume.restrict (D.carrier : Set (Space n)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  let c := Real.exp (-J0)
  let C := Real.exp J0
  have hc : 0 < c := Real.exp_pos _
  have hC : 0 ≤ C := (Real.exp_pos _).le
  let E := (domainMeasure n D.carrier).real univ *
    (C*(1+B^2)^max 1 (p/2))/(c*cappedRelativeEnergyConstant p)
  have hE : 0 ≤ E := by
    have hcρ := cappedRelativeEnergyConstant_pos p
    dsimp only [E]
    positivity
  refine ⟨H,E,hE,hbase,hgrad,?_⟩
  intro b hb hbound ε hε hε1 L hL
  have hγm : Measurable (fun x => Real.exp (b x)) := hb.exp.continuous.measurable
  have hlower : ∀ᵐ x ∂domainMeasure n D.carrier,c ≤ Real.exp (b x) := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound x hx)).1
  have hupper : ∀ᵐ x ∂domainMeasure n D.carrier,Real.exp (b x) ≤ C := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound x hx)).2
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨U,htrace,hmin,hweak⟩ := exists_weighted_capped_weak_Dirichlet_solution
    (by omega : 0 < n) D.bounded p hp (fun x => Real.exp (b x)) hγm
    c C hc hC hlower hupper ε L hε hLp H
  refine ⟨U,htrace,hweak,nativeCappedRelativeSize_integrable p ε L hp hε hLp U,?_⟩
  apply capped_minimizer_relative_energy_bound p hp (fun x => Real.exp (b x)) hγm
    c C hc hC hlower hupper H B hB hH ε L hε hε1 hL U
  exact hmin H (by
    simp only [sub_self]
    exact (wkp0SubmoduleOn (n := n) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space n)))).toSubmodule.zero_mem)

end WeightedCalderon.Extension
