module
public import ActualH10ClosedScalarReadout
/-! Closed continuous readings of the ACTUAL native gradient derive its
finite bound, hence ONE zero-frontier scalar with its TRUE interior
classical derivative. No scalar continuity, differentiability or
pointwise Sobolev representative is assumed. Pinned Mathlib compact
bounds/PiLp norm and reviewed H10 zero extension/classical-reading
parents are reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_gradient_bound_of_closed_readings
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (U : H1SpaceOn n Ω)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure Ω))
    (hGRead : ∀ i,G i =ᵐ[SobolevSpace.domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i) U) :
    ∃ N : ℝ,0≤N ∧ ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,‖wkpGradientCLM U x‖≤N := by
  classical
  have hBound (i : Fin n) := hK.exists_bound_of_continuousOn (hGC i)
  choose B hB using hBound
  let N : ℝ := ∑ i : Fin n,|B i|
  refine ⟨N,by dsimp only [N]; positivity,?_⟩
  filter_upwards [wkpGradientCLM_apply_ae U,ae_all_iff.mpr hGRead,
    ae_restrict_mem hΩ.measurableSet] with x hg hgr hx
  calc
    ‖wkpGradientCLM U x‖≤∑ i : Fin n,‖(wkpGradientCLM U x) i‖ :=
      PiLp.norm_le_sum_norm _
    _≤N := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hg i]
      change ‖wkpCoordinateCLM (singleDerivIndex n i) U x‖≤|B i|
      rw [←hgr i]
      exact (hB i x (subset_closure hx)).trans (le_abs_self (B i))

theorem exists_actual_smooth_domain_closed_C1_scalar_of_gradient_readings
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (G : Fin (m+1) → Space (m+1) → ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure (D.carrier : Set (Space (m+1)))))
    (hGRead : ∀ i,G i =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1))))) :
    ∃ (v : Space (m+1) → ℝ) (C : ℝ≥0),
      Continuous v ∧ HolderOnWith C 1 v (closure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0) ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        wkpBaseCoordinateCLM (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ∧
      ContDiffOn ℝ 1 v (D.carrier : Set (Space (m+1))) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),HasFDerivAt v
        (∑ i : Fin (m+1),G i x •
          (EuclideanSpace.proj i : Space (m+1) →L[ℝ] ℝ)) x := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨N,hN,hCap⟩ := exists_actual_native_gradient_bound_of_closed_readings
    D.carrier.isOpen D.bounded.isCompact_closure
    (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) G hGC hGRead
  obtain ⟨A,hA,hAi⟩ :=
    WeightedCalderon.GreenSource.exists_smooth_physical_boundary_atlas D
  obtain ⟨v,C,hv,hHolder,hZero,hRead⟩ :=
    exists_actual_H10_closed_zero_scalar_of_gradient_bound A U N hN hCap
  have hClass := actual_native_H1_classical_of_closed_readings
    D.carrier.isOpen (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    v G hv.continuousOn hGC hRead hGRead
  exact ⟨v,C,hv,hHolder,hZero,hRead,hClass.1,hClass.2⟩

end WeightedCalderon.CriticalRegularity
