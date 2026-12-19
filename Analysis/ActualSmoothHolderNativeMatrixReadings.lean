module
public import ActualSmoothSPDNativeW1Matrix
public import ActualSmoothHolderMatrixReadings
/-! Actual native W1-infinity coefficients matching the actual closed
Holder coefficient and row-derivative readings are constructed before
an arbitrary propositional consumer. All scalar/native operations stay
outside the later full-second-jet inverse assembly. No native matrix,
ellipticity or reading certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_smooth_holder_native_matrix_readings_eliminate
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (r : Space (m+1) → closure (D.carrier : Set (Space (m+1))))
    (hR : ∀ x∈(D.carrier : Set (Space (m+1))),
      (r x : Space (m+1))=x)
    (α : ℝ) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (Ar dAr : Fin (m+1)→Fin (m+1)→
      HolderScalar (closure (D.carrier : Set (Space (m+1)))) α)
    (hAr : ∀ (i j : Fin (m+1))
      (x : closure (D.carrier : Set (Space (m+1)))),
      holderScalarValue (closure (D.carrier : Set (Space (m+1)))) (Ar i j) x
        =G x i j)
    (hDAr : ∀ (i j : Fin (m+1))
      (x : closure (D.carrier : Set (Space (m+1)))),
      holderScalarValue (closure (D.carrier : Set (Space (m+1)))) (dAr i j) x
        =PDE.partialDeriv i (fun y => G y i j) x)
    (P : Prop)
    (h : ∀ (WA : Fin (m+1)→Fin (m+1)→WkpSpaceOn (m+1) 1 ∞
        (D.carrier : Set (Space (m+1)))) (κ : ℝ),
      (∀ i j,(wkpBaseCoordinateCLM (WA i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => holderScalarValue (closure (D.carrier : Set (Space (m+1))))
            (Ar i j) (r x)) →
      (∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) i) (WA i j) :
          Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => holderScalarValue (closure (D.carrier : Set (Space (m+1))))
            (dAr i j) (r x)) →
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (WA i j)) κ →
      P) : P := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨WA,κ,hκ,hBase,hFirst,hUE⟩ :=
    exists_actual_smooth_SPD_native_W1_matrix
      (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))
      D.carrier.isOpen D.bounded G hG
  have hRead (i j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (WA i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => holderScalarValue (closure (D.carrier : Set (Space (m+1))))
            (Ar i j) (r x) := by
    filter_upwards [hBase i j,ae_restrict_mem D.carrier.isOpen.measurableSet]
      with x hx hxD
    rw [hAr i j (r x),hR x hxD]
    exact hx
  have hDRead (i j : Fin (m+1)) :
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) (WA i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => holderScalarValue (closure (D.carrier : Set (Space (m+1))))
            (dAr i j) (r x) := by
    filter_upwards [hFirst i i j,ae_restrict_mem D.carrier.isOpen.measurableSet]
      with x hx hxD
    rw [hDAr i j (r x),hR x hxD]
    exact hx
  exact h WA κ hRead hDRead hUE

end WeightedCalderon.HolderBanach
end
