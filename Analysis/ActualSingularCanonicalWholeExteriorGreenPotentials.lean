module
public import ActualWeightedWholeExteriorJoinedMetricRoom
public import ActualSingularCanonicalFullPhysicalSource
public import ActualSingularFullPhysicalSourceConclusions
public import ActualSingularAccessibleRoomGreenPotentials

/-! Generic preceding-type singular weighted forms construct their OWN SAME
full constrained H01 source and Green kernel containing the WHOLE exterior O
and the ENTIRE boundary-joined
regular union. No nonlinear scalar or original weak equation is assumed.
The selected actual M/lift/G/Q, ALL-state canonical weighted field and every critical/finite-energy form test are
retained. Genuine column laws and diagonal joint integrability are constructed.
Codex AI; attributed exact singular completion/H01,
native joined-room kernel and actual metric gluing proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_singular_whole_exterior_joined_source_greenGerm_with_canonical_potentials
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hn : 3 ≤ m+1)
    (hClosure : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hFront : frontier (O : Set (Space (m+1))) =
      frontier (D.carrier : Set (Space (m+1))) ∪
        frontier (Dhat.carrier : Set (Space (m+1))))
    (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))), a x ≠ 0)
    (haR : ContDiffOn ℝ ∞ a (boundaryJoinedRegular D.carrier a
      (frontier (D.carrier : Set (Space (m+1))))))
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (hB : IsCoercive (exteriorMatrixForm O
      (frontier (Dhat.carrier : Set (Space (m+1)))) bE))
    (hBsym : ∀ u v : partialDirichletH1 O
      (frontier (Dhat.carrier : Set (Space (m+1)))),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE u v =
        exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE v u)
    (N : Set (Space (m+1))) (hN : IsOpen N)
    (hΓN : frontier (D.carrier : Set (Space (m+1))) ⊆ N)
    (hON : (O : Set (Space (m+1))) ⊆ N)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (hMatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N, ∀ i j,
      CalderonN.divergenceCoeff g x i j = LinearizedLocal.coefficient p γ a i j x)
    (hRep : ∀ i j, (bE i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))]
        fun x => CalderonN.divergenceCoeff g x i j) :
    let S := frontier (Dhat.carrier : Set (Space (m+1)))
    let M := actualSingularInteriorSpace D hp γ a hγ ha
    let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
    let hΓO : S ⊆ frontier (O : Set (Space (m+1))) := by
      rw [hFront]; exact subset_union_right
    ∃ (Z : (partialDirichletH1 O S × M.toSubmodule) →L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he : ∀ u z, restrictCLM O.isOpen.measurableSet
        (subset_univ (O : Set (Space (m+1)))) (Z (u,z)) = u.val),
      let Q := exteriorEnlargedH10Source Dhat O hΓO bE hB M.toSubmodule L Z he
      (∀ u z,
        (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (Z (u,z)) x))
          =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
            ((L u+z.val : Lp (Space (m+1)) 2
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
                Space (m+1)→Space (m+1))) ∧
      ActualSingularFullPhysicalSourceConclusions D Dhat O p γ a bE Q ∧
      ∃ (T : Set (Space (m+1))) (G : CalderonN.MetricField (m+1))
        (cover : ∀ q ∈ WeightedCalderon.SuperquadraticSource.regularOffDiagonal T,
          ∃ r : ActualSourceKernelRectangle Dhat Q T, q.1 ∈ r.V ∧ q.2 ∈ r.U),
        let H := actualPatchedSourceKernel Dhat Q T cover
        IsOpen T ∧ (O : Set (Space (m+1))) ⊆ T ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ T ∧
        boundaryJoinedRegular D.carrier a
          (frontier (D.carrier : Set (Space (m+1)))) ⊆ T ∧
        T ⊆ Dhat.carrier ∧ T ⊆ exteriorAccessible D.carrier a ∧
        CalderonN.SmoothMetric T G ∧ EqOn G g N ∧
        EqOn G (linearizedMetric p γ a)
          (boundaryJoinedRegular D.carrier a
            (frontier (D.carrier : Set (Space (m+1))))) ∧
        CalderonN.GreenGerm T G H ∧ LocallyIntegrableOn H (T ×ˢ T) volume ∧
        Measurable H ∧ (∀ x y, H (x,y) = H (y,x)) ∧
        (∀ q, q ∉ CalderonN.OffDiagonal T → H q = 0) ∧
        ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T ∧
          (∀ f : SmoothTest Dhat.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q (nativeCompactTestSource
                (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
              (∫ y,H (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))=v x) := by
  dsimp only
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let M := actualSingularInteriorSpace D hp γ a hγ ha
  let L := actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S
  have hΓO : S ⊆ frontier (O : Set (Space (m+1))) := by
    rw [hFront]; exact subset_union_right
  obtain ⟨Z,hZ⟩ := exists_actual_singular_globalH1_coupling
    D Dhat O hClosure hExterior hFront hp hp2 γ a hγ ha hne
  let he := fun u z => (hZ u z).1
  have hFull := actual_singular_full_physical_source_of_globalH1_coupling
    D Dhat O hClosure hExterior hFront hp hp2 γ a hγ ha hne Z hZ
  let Q := exteriorEnlargedH10Source Dhat O hΓO bE hB M.toSubmodule L Z he
  have hf := hFull bE hB
  have hGlobal := fun F Φ hCrit hEnergy => (hf.2 F Φ hCrit hEnergy).2.2.2
  have hSymQ : ∀ F H, ⟪baseCoordCLM (Q F),H⟫_ℝ = ⟪F,baseCoordCLM (Q H)⟫_ℝ :=
    exteriorEnlargedH10Source_selfadjoint Dhat O hΓO bE hB M.toSubmodule
      L Z he hBsym
  obtain ⟨T,G,hT,hOT,hΓT,hRT,hTD,hTA,hTN,hG,hGN,hGR,hInterior⟩ :=
    exists_actual_weighted_whole_exterior_joined_metric_room
      D Dhat O hn hp hClosure hExterior γ a hγ ha hne haR
        N hN hΓN hON g hg hMatch
  have hTR : T ⊆ regularNeighborhood D.carrier a :=
    hTA.trans (exteriorAccessible_subset_regularNeighborhood D.carrier a)
  have hRsub := boundaryJoinedRegular_subset_regular
    (D.carrier : Set (Space (m+1))) a (frontier (D.carrier : Set (Space (m+1))))
  have hExteriorMatch : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))), x ∈ T → CalderonN.divergenceCoeff G x i j = bE i j x := by
    intro i j
    filter_upwards [hRep i j,ae_restrict_mem O.isOpen.measurableSet] with x hx hxO hxT
    have hxN : x ∈ N := hON hxO
    have hVal := hGN hxN
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! hx.symm
  obtain ⟨cover,hGreen,hJoint,hMeas,hSym,hZero,hPoint⟩ :=
    exists_actual_singular_accessible_room_source_greenGerm_with_potentials
      D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
        T hT hTD G hG hTR hInterior hExteriorMatch hSymQ hn hΓT
  refine ⟨Z,he,(fun u z => (hZ u z).2.2.1),hf,T,G,cover,?_⟩
  exact ⟨hT,hOT,hΓT,hRT,hTD,hTA,hG,hGN,hGR,hGreen,hJoint,hMeas,hSym,hZero,hPoint⟩

end WeightedCalderon.PhysicalExterior
