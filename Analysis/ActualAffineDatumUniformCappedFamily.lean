module
public import ActualAffineDatumGlobalCappedGradientBound
public import ActualAffineSmoothDatumJetBounds
public import CappedOriginalUniformEnergy
/-! ONE actual cap-family energy and gradient budget before ALL |t|<=1.
The common affine jet and true global Moser bounds are proved upstream;
the actual datum graphs and variational cap states are constructed here.
Original gamma is retained in the weak law. Codex AI
reuses attributed native variational/energy/log-extension proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem exists_actual_uniform_affine_original_weight_capped_family
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p) (γ : Space (m+1) → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (f h : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ∃ E N : ℝ, 0 ≤ E ∧ 0 < N ∧
      ∀ t : ℝ, |t| ≤ 1 →
      ∃ G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] (f+t•h) ∧
        (wkpGradientCLM G : Space (m+1) → Space (m+1))
          =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient (f+t•h) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ L : ℝ, 1 ≤ L →
        ∃ U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
            (Ω := (D.carrier : Set (Space (m+1)))) ∧
          (∀ V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
            Integrable (nativeCappedFluxPair p γ ε L U V)
              (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
            (∫ x, nativeCappedFluxPair p γ ε L U V x
              ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0) ∧
          Integrable (nativeCappedRelativeSize p ε L U)
            (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
          (∫ x, nativeCappedRelativeSize p ε L U x
            ∂SobolevSpace.domainMeasure (m+1) D.carrier) ≤ E ∧
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
            ‖wkpGradientCLM U x‖ ≤ N) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))) := ⟨by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨b,O,c,C,_,hb,hbc,hKO,hmatch,hc,hC,_,hbound⟩ :=
    exists_original_weight_global_log_bounds D γ hγ
  let γ0 : Space (m+1) → ℝ := fun x => Real.exp (b x)
  have hγ0 : Measurable γ0 := hb.exp.continuous.measurable
  have hγeq : γ0 =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  obtain ⟨B,hB,hBudget⟩ := exists_actual_uniform_affine_smooth_datum_C2_budget
    (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure f h hf hh
  let E := (SobolevSpace.domainMeasure (m+1)
    (D.carrier : Set (Space (m+1)))).real univ *
      (C * (1+B^2)^max 1 (p/2)) / (c*cappedRelativeEnergyConstant p)
  have hE : 0 ≤ E := by
    have hCρ := cappedRelativeEnergyConstant_pos p
    dsimp only [E]
    positivity
  obtain ⟨A,hA,hGrad⟩ :=
    exists_actual_uniform_affine_global_capped_gradient_bound D p hp f h b hf hh hb hbc
  let N := A*((SobolevSpace.domainMeasure (m+1)
    (D.carrier : Set (Space (m+1)))).real univ+1+E)^((2*cappedIterationBaseExponent p)⁻¹)
  have hN : 0 < N := by
    have hvol : 0 ≤ (SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))).real univ := ENNReal.toReal_nonneg
    have hi : 0 < (SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))).real univ+1+E := by linarith
    exact mul_pos hA (Real.rpow_pos_of_pos hi _)
  refine ⟨E,N,hE,hN,?_⟩
  intro t ht
  obtain ⟨G,_,_,hbase,hgrad,_⟩ := exists_native_H1_smooth_prescribed_datum
    D.carrier.isOpen D.bounded (f+t•h) (hf.add (hh.const_smul t))
  have hG : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      ‖wkpGradientCLM G x‖ ≤ B := by
    filter_upwards [hgrad,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    rw [hx]
    exact (hBudget t ht x (subset_closure hxD)).2.1
  refine ⟨G,hbase,hgrad,?_⟩
  intro ε hε hε1 L hL
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
  obtain ⟨U,htrace,hmin,hweak⟩ := exists_weighted_capped_weak_Dirichlet_solution
    (by omega : 0 < m+1) D.bounded p hp γ0 hγ0 c C hc hC.le
    (Eventually.of_forall fun x => (hbound x).1)
    (Eventually.of_forall fun x => (hbound x).2.1) ε L hε hLp G
  have hEnergy : (∫ x, nativeCappedRelativeSize p ε L U x
      ∂SobolevSpace.domainMeasure (m+1) D.carrier) ≤ E := by
    apply capped_minimizer_relative_energy_bound p hp γ0 hγ0 c C hc hC.le
      (Eventually.of_forall fun x => (hbound x).1)
      (Eventually.of_forall fun x => (hbound x).2.1) G B (by linarith) hG ε L hε hε1 hL U
    exact hmin G (by
      simp only [sub_self]
      exact (wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule.zero_mem)
  have hCap := hGrad E hE t ht ε hε hε1 L hL U G hbase htrace hweak hEnergy
  refine ⟨U,htrace,?_,nativeCappedRelativeSize_integrable p ε L hp hε hLp U,hEnergy,hCap⟩
  intro V
  obtain ⟨hi,hz⟩ := hweak V
  have heq : nativeCappedFluxPair p γ0 ε L U V
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
        nativeCappedFluxPair p γ ε L U V := by
    filter_upwards [hγeq] with x hx
    unfold nativeCappedFluxPair
    rw [hx]
  exact ⟨hi.congr heq,(integral_congr_ae heq).symm.trans hz⟩

end WeightedCalderon.Extension
end
