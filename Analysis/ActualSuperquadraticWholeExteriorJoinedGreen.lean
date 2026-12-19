module
public import ActualWeightedWholeExteriorJoinedMetricRoom
public import ActualSuperquadraticJoinedGreenDistribution

/-! Actual preceding-type superquadratic form kernels on the whole boundary-
joined regular union. No original nonlinear scalar or weak PDE is assumed.
The actual M, compact H1 realizations, both source coordinates and SAME varying
Q_K kernels are constructed by the attributed checked factories. Only the
regular metric/tensor data of Section 4 remain explicit.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace CalderonN
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_superquadratic_whole_exterior_joined_green_distribution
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
    (hp : 2 < p) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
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
    let hΓO : frontier (Dhat.carrier : Set (Space (m+1))) ⊆
      frontier (O : Set (Space (m+1))) := by rw [hFront]; exact subset_union_right
    ∃ (T : Set (Space (m+1))) (G : CalderonN.MetricField (m+1))
      (hT : IsOpen T) (hG : CalderonN.SmoothMetric T G),
      (O : Set (Space (m+1))) ⊆ T ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T ∧
      boundaryJoinedRegular D.carrier a
        (frontier (D.carrier : Set (Space (m+1)))) ⊆ T ∧
      T ⊆ Dhat.carrier ∧ T ⊆ exteriorAccessible D.carrier a ∧
      EqOn G g N ∧ EqOn G (linearizedMetric p γ a)
        (boundaryJoinedRegular D.carrier a
          (frontier (D.carrier : Set (Space (m+1))))) ∧
    ∃ H : (Space (m+1))×(Space (m+1))→ℝ,
      (∀ (K : Set (Space (m+1))),IsCompact K → K⊆T →
        Nonempty (SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T G K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T G K,
          EqOn H w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1))))) ∧
    let S : Opens (Space (m+1)) := ⟨T,hT⟩
    let D := actualMetricGreenKernelDistribution S G H
    GreenGerm T G H ∧ LocallyIntegrableOn H (T ×ˢ T) volume ∧
    Measurable H ∧ (∀ x y, H (x,y) = H (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T → H q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : (Space (m+1)) × (Space (m+1)) =>
        Ψ z * (chartVolume G z.1 * H z * chartVolume G z.2))
        ((volume.restrict T).prod (volume.restrict T)) ∧
      D Ψ = ∫ z : (Space (m+1)) × (Space (m+1)),
        Ψ z * (chartVolume G z.1 * H z * chartVolume G z.2)
        ∂((volume.restrict T).prod (volume.restrict T))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S G hG Ψ) =
        ∫ x, Ψ (x,x) * chartVolume G x ∂volume.restrict T) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S G hG
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume G x ∂volume.restrict T) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : (Space (m+1)) × (Space (m+1)) => chartVolume G z.1 * H z * chartVolume G z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set ((Space (m+1)) × (Space (m+1))))) ⊤ := by
  dsimp only
  obtain ⟨T,G,hT,hOT,hΓT,hRT,hTD,hTA,hTN,hG,hGN,hGR,hInterior⟩ :=
    exists_actual_weighted_whole_exterior_joined_metric_room
      D Dhat O hn (by linarith) hClosure hExterior γ a hγ ha hne haR
        N hN hΓN hON g hg hMatch
  have hRsub := boundaryJoinedRegular_subset_regular
    (D.carrier : Set (Space (m+1))) a (frontier (D.carrier : Set (Space (m+1))))
  have hExteriorMatch : ∀ i j, ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))), x ∈ T → CalderonN.divergenceCoeff G x i j = bE i j x := by
    intro i j
    filter_upwards [hRep i j,ae_restrict_mem O.isOpen.measurableSet] with x hx hxO hxT
    have hxN : x ∈ N := hON hxO
    have hVal := hGN hxN
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! hx.symm
  refine ⟨T,G,hT,hG,hOT,hΓT,hRT,hTD,hTA,hGN,hGR,?_⟩
  exact exists_actual_superquadratic_joined_green_distribution
    D Dhat O hn hClosure hExterior hFront hp γ a hγ ha hne bE hB hBsym
      T hT hTD hTA hΓT G hG hInterior hExteriorMatch

end WeightedCalderon.PhysicalExterior
