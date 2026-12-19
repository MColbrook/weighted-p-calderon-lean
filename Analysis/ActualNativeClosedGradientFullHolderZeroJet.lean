module
public import ActualSmoothDomainClosedC1Scalar
public import ActualCompactHolderScalarReading
public import ActualMeasuredClassicalFullHolderZeroJet
/-! A genuine native H10 state and closed readings of its actual gradient,
with the TRUE interior derivative of that gradient, construct an actual
full zero-frontier C2 Holder graph. The scalar representative, scalar
derivative, lower Holder bounds and full-algebra membership are DERIVED.
No classical scalar or global H2 certificate is input. The remaining
gradient-derivative hypothesis is explicit for later discharge by the
source-only physical Hessian theorem. Reviewed native zero extension,
weak-to-classical and actual full jet realization are reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

theorem exists_actual_zero_fullHolder2_of_native_closed_gradient_jet
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Boundary.C1ExtensionAtlas n Ω)
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
    (U : H10SpaceOn n Ω) {γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure Ω))
    (hGRead : ∀ i,G i =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i) (U : H1SpaceOn n Ω))
    (C : ℝ≥0) (hHH : ∀ i j,HolderOnWith C γ (H i j) (closure Ω))
    (hDG : ∀ i,∀ x∈Ω,HasFDerivAt (G i)
      (∑ j : Fin n,H i j x •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    ∃ Z : fullHolder2ZeroBoundary (closure Ω) n r Ω A.isOpen (γ : ℝ)
        {x | (x : EuclideanSpace ℝ (Fin n))∈frontier Ω},
      ((fun x => holderScalarValue (closure Ω) Z.val.val.1 (r x))
        =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (U : H1SpaceOn n Ω)) ∧
      (∀ (i : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.1 i) x=G i x) ∧
      ∀ (i j : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.2 i j) x=H i j x := by
  classical
  letI : Boundary.C1ExtensionAtlas n Ω := A
  obtain ⟨N,hN,hCap⟩ := exists_actual_native_gradient_bound_of_closed_readings
    A.isOpen A.bounded.isCompact_closure (U : H1SpaceOn n Ω) G hGC hGRead
  obtain ⟨v,_Cv,hv,_hvHolder,hZero,hRead⟩ :=
    exists_actual_H10_closed_zero_scalar_of_gradient_bound A U N hN hCap
  have hClass := actual_native_H1_classical_of_closed_readings
    A.isOpen (U : H1SpaceOn n Ω) v G hv.continuousOn hGC hRead hGRead
  have hMem : ∀ᵐ x ∂domainMeasure n Ω,x∈Ω :=
    ae_restrict_mem A.isOpen.measurableSet
  exact exists_actual_zero_fullHolder2_of_measured_classical_jet r hR
    (domainMeasure n Ω) (wkpBaseCoordinateCLM (U : H1SpaceOn n Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) hMem hγ0 hγ1
    v G H hv.continuousOn hGC hZero C hHH hClass.2 hDG hRead

end WeightedCalderon.HolderBanach
end
