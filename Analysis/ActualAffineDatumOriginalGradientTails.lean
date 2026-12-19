module
public import ActualAffineDatumGlobalGradientTails
public import SourceOriginalGradientTails
/-! SAME original capped gradient tails, one level before the affine parameter. The common actual datum jet budget and genuine H2 datum transfer are constructed. Codex AI adapts the attributed native tail/datum proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_uniform_affine_original_signed_gradient_tails {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f h b : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b) :
    ∃ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))),
      (∀ a,ContDiff ℝ ∞ (A.chart a)) ∧ (∀ a,ContDiff ℝ ∞ (A.chart a).symm) ∧
      ∃ K : ℝ,0 < K ∧ ∀ t : ℝ,|t|≤1 → ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] (f+t•h) →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ i : Fin (m+1),
          actualPhysicalUpperTail A K (partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule ∧
          actualPhysicalUpperTail A K (-partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  obtain ⟨A,hA,hAi,k,hk,hbuild⟩ :=
    exists_actual_uniform_affine_global_signed_gradient_tails D p hp f h b hf hh hb
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  obtain ⟨P⟩ := exists_actual_source_inwardPartition D
  obtain ⟨N,hN1,hDatumJets⟩ := exists_actual_uniform_affine_smooth_datum_C2_budget
    (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure f h hf hh
  have hN : 0<N := zero_lt_one.trans_le hN1
  have hDatum (t:ℝ) (ht:|t|≤1) (x:Space (m+1)) (hx:x∈D.carrier) (i:Fin (m+1)) :
      |gradient (f+t•h) x i|≤N := by
    have hcomp : |gradient (f+t•h) x i|≤‖gradient (f+t•h) x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (f+t•h) x) i
    exact hcomp.trans (hDatumJets t ht x (subset_closure hx)).2.1
  refine ⟨A,hA,hAi,k+N,add_pos hk hN,?_⟩
  intro t ht ε L hε hL U H hH htrace hweak
  obtain ⟨W0,hLow,hTails⟩ := hbuild t ht ε L hε hL U H hH htrace hweak
  obtain ⟨G,hG,hGrad,hHess⟩ := exists_actual_H2_datum_of_smooth_native_value
    D.carrier.isOpen D.bounded (f+t•h) (hf.add (hh.const_smul t)) H hH
  have hGcap : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i : Fin (m+1),|baseRepresentative (partialDerivCLM i G) x|≤N := by
    filter_upwards [hGrad,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) G),
      ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hg hrow hx i
    have hb : wkpBaseCoordinateCLM (partialDerivCLM i G) x=gradient (f+t•h) x i := by
      rw [native_first_field_base_eq_lower_coordinate]
      exact (hrow i).symm.trans (congrArg (fun q : Space (m+1) => q i) hg)
    change |wkpBaseCoordinateCLM (partialDerivCLM i G) x|≤N
    rw [hb]
    exact hDatum t ht x hx i
  refine ⟨W0+G,?_,actual_signed_tail_H10_of_H2_add_bounded_datum A P W0 G k N hGcap hTails⟩
  rw [map_add,hLow,hG,sub_add_cancel]

end WeightedCalderon.CriticalRegularity
