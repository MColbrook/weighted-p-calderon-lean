module
public import SourceExteriorCappedTests

/-! Source-only construction of EVERY actual cube-vanishing H10 gradient test.
The true source atlas/inward partition, SAME-U H2 and both global signed
component tails are constructed from the original weighted capped weak
Dirichlet state. The genuine native trace order ideal/weak chain rule then
applies to any actual C1 globally Lipschitz cube-vanishing map, including
both the PDE-testing power map and the Sobolev weighted half-power map.
No unknown range, H2/tail/test or PDE estimate certificate is supplied.
Proof reuse: generalizes the actual earlier SourceExteriorCappedTests
assembly by this same AI author; attributed source/trace/native-H2 proofs
through imports. Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_actual_source_cube_vanishing_gradient_tests {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ K : ℝ,0 < K ∧ ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ (C : ℝ≥0) (J : Space (m+1) → Space (m+1)),ContDiff ℝ 1 J → LipschitzWith C J →
        (∀ q : Space (m+1),(∀ i,|q i| ≤ K) → J q=0) →
        ∃ T : Fin (m+1) → H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ j,
            baseRepresentative (T j).val x=J (wkpGradientCLM U x) j) ∧
          ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ j k,
            wkpCoordinateCLM (singleDerivIndex (m+1) k) (T j).val x=
              fderiv ℝ J (wkpGradientCLM U x) (wkpGradientCLM (partialDerivCLM k W) x) j := by
  obtain ⟨A,hA,hAi,K,hK,hbuild⟩ :=
    exists_actual_source_uniform_original_signed_gradient_tails D p hp γ hγ f hf
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  obtain ⟨P⟩ := exists_actual_source_inwardPartition D
  refine ⟨K,hK,?_⟩
  intro ε L hε hL U G hG htrace hweak
  obtain ⟨W,hLow,hTails⟩ := hbuild ε L hε hL U G hG htrace hweak
  let Tplus (i : Fin (m+1)) : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))) :=
    ⟨actualPhysicalUpperTail A K (partialDerivCLM i W),(hTails i).1⟩
  let Tminus (i : Fin (m+1)) : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))) :=
    ⟨actualPhysicalUpperTail A K (-partialDerivCLM i W),(hTails i).2⟩
  have hgrad := wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hplus : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ i,
      baseRepresentative (Tplus i).val x=
        max (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0 := by
    filter_upwards [ae_all_iff.2 (fun i => actualPhysicalUpperTail_base_ae A K (partialDerivCLM i W)),hgrad]
      with x ht hg i
    change baseRepresentative (actualPhysicalUpperTail A K (partialDerivCLM i W)) x=_
    rw [ht i]
    have he : baseRepresentative (partialDerivCLM i W) x=
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i := by
      change wkpBaseCoordinateCLM (partialDerivCLM i W) x=_
      rw [native_first_field_base_eq_lower_coordinate]
      exact (hg i).symm
    rw [he]
  have hneg (i : Fin (m+1)) :
      (baseRepresentative (-partialDerivCLM i W) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => -baseRepresentative (partialDerivCLM i W) x := by
    change (wkpBaseCoordinateCLM (-partialDerivCLM i W) : Space (m+1) → ℝ) =ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hminus : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),∀ i,
      baseRepresentative (Tminus i).val x=
        max (-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0 := by
    filter_upwards [ae_all_iff.2 (fun i => actualPhysicalUpperTail_base_ae A K (-partialDerivCLM i W)),
      ae_all_iff.2 hneg,hgrad] with x ht hn hg i
    change baseRepresentative (actualPhysicalUpperTail A K (-partialDerivCLM i W)) x=_
    rw [ht i,hn i]
    have he : baseRepresentative (partialDerivCLM i W) x=
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i := by
      change wkpBaseCoordinateCLM (partialDerivCLM i W) x=_
      rw [native_first_field_base_eq_lower_coordinate]
      exact (hg i).symm
    rw [he]
  refine ⟨W,hLow,?_⟩
  intro C J hJ hLip hzero
  obtain ⟨T,hT,hDT⟩ := exists_native_H10_cube_vanishing_gradient_tests P D.bounded W K hK.le
    C J hJ hLip hzero Tplus Tminus hplus hminus
  refine ⟨T,?_,?_⟩
  · simpa only [hLow] using hT
  · simpa only [hLow] using hDT

end WeightedCalderon.Extension
