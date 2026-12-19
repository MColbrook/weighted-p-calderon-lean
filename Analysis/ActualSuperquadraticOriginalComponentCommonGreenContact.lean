module
public import ActualSuperquadraticDataPairedJoinedGreenGerms
public import ActualOriginalJoinedRegularMetricRoom
public import ActualCommonOriginalConductivityCollar
/-! Actual original backgrounds and one common original conductivity collar
construct genuine common-metric Green contact on the TRUE second regular
component. Both full joined metric rooms and their accessibility are derived.
The actual DATA/common-B compact source families construct the kernels.
No caller Green, response, potential or continuation certificate is supplied.
Codex AI; attributed original joined metric, actual
exterior accessibility, compact coupled source and true Green patch reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.CriticalRegularity WeightedCalderon.Accessibility
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem exists_actual_superquadratic_original_component_common_green_contact
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1) (hp : 2<p)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hFront : frontier (O : Set X)=frontier (D.carrier : Set X)∪frontier (Dhat.carrier : Set X))
    (hContact : frontier (D.carrier : Set X)⊆closure (O : Set X))
    (γ1 γ2 F1 F2 : X→ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hF1 : ContDiff ℝ 1 F1) (hF2 : ContDiff ℝ 1 F2)
    (ha1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)))
    (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
    (hRelative2 : ContDiffOn ℝ ∞ F2
      (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),gradient F1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),gradient F2 x≠0)
    (hData : actualSuperquadraticDataForm D hp γ1 (gradient F1) hγ1 ha1=
      actualSuperquadraticDataForm D hp γ2 (gradient F2) hγ2 ha2)
    (A1 : MetricField (m+1)) (hA1 : SmoothMetric univ A1)
    (hAM1 : EqOn A1 (linearizedConductivity p γ1 (gradient F1))
      (closure (D.carrier : Set X)))
    (N0 : Set X) (hN0 : IsOpen N0)
    (hΓN0 : frontier (D.carrier : Set X)⊆N0) (hN0D : N0⊆Dhat.carrier)
    (hAM2 : EqOn A1 (linearizedConductivity p γ2 (gradient F2))
      ((D.carrier : Set X)∩N0))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set X)),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE u v=
        exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE v u)
    (hBE : ∀ i j,(bE i j : X→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set X)]
        fun x => divergenceCoeff (conductivityMetricField A1) x i j)
    (P : X) (hP : P∈frontier (D.carrier : Set X))
    (seed : X) (hSeed : seed∈D.carrier) (hNonSeed : gradient F2 seed≠0)
    (hPC : P∈closure (connectedComponentIn
      ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed)) :
    let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed
    let g0 := conductivityMetricField A1
    ∃ (N : Set X) (H1 H2 : X×X→ℝ),
      IsOpen N ∧ frontier (D.carrier : Set X)⊆N ∧ N⊆N0 ∧
      SmoothMetric N g0 ∧ P∈N ∧ P∈closure (O : Set X) ∧
      GreenGerm N g0 H1 ∧ GreenGerm N g0 H2 ∧
      GreenGerm C (linearizedMetric p γ1 (gradient F1)) H1 ∧
      GreenGerm C (linearizedMetric p γ2 (gradient F2)) H2 ∧
      EqOn H1 H2 (OffDiagonal ((O : Set X)∩N)) := by
  classical
  dsimp only
  let C := connectedComponentIn ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed
  let g0 := conductivityMetricField A1
  have hg0 : SmoothMetric univ g0 := smoothMetric_conductivity A1 hA1.1 hA1.2
  have hDiv0 (x : X) (i j : Fin (m+1)) : divergenceCoeff g0 x i j=A1 x i j :=
    divergenceCoeff_conductivity (by omega) A1 hA1.2 (mem_univ x) i j
  have hMD1 (x : X) (hx : x∈D.carrier) (i j : Fin (m+1)) :
      divergenceCoeff g0 x i j=LinearizedLocal.coefficient p γ1 (gradient F1) i j x := by
    rw [hDiv0,hAM1 (subset_closure hx)]
    rfl
  have hMD2 (x : X) (hx : x∈(D.carrier : Set X)∩N0) (i j : Fin (m+1)) :
      divergenceCoeff g0 x i j=LinearizedLocal.coefficient p γ2 (gradient F2) i j x := by
    rw [hDiv0,hAM2 hx]
    rfl
  obtain ⟨hC,hConn,_hSeedC,hCS,_hRest⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn (by linarith) γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
  have hCD : C⊆D.carrier := hCS.trans inter_subset_left
  have hDAcc : (D.carrier : Set X)⊆exteriorAccessible D.carrier (gradient F1) :=
    regular_component_joined_boundary_accessible D (gradient F1) ha1
      (D.carrier : Set X) D.connected.2
      (fun x hx => ⟨hx,hNon1 x (subset_closure hx)⟩)
      P hP (frontier_subset_closure hP) (hNon1 P (frontier_subset_closure hP))
  have hCAcc : C⊆exteriorAccessible D.carrier (gradient F2) :=
    regular_component_joined_boundary_accessible D (gradient F2) ha2
      C hConn.2 hCS P hP hPC (hne2 P hP)
  obtain ⟨Ty,g2,_hTyEq,hTy,hΓTy,hCTy,hTySub,_hNonTy,hg2,hg2N,hg2C,hMDTy⟩ :=
    exists_actual_original_joined_regular_metric_room
      D hn (by linarith) γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
        N0 hN0 hΓN0 hne2 g0 hg0 hMD2
  let T1 : Set X := (Dhat.carrier : Set X)∩exteriorAccessible D.carrier (gradient F1)
  let T2 : Set X := Ty∩(Dhat.carrier : Set X)∩exteriorAccessible D.carrier (gradient F2)
  have hT1 : IsOpen T1 := Dhat.carrier.isOpen.inter (exteriorAccessible_isOpen _ _)
  have hT2 : IsOpen T2 := (hTy.inter Dhat.carrier.isOpen).inter (exteriorAccessible_isOpen _ _)
  have hΓT1 : frontier (D.carrier : Set X)⊆T1 := by
    intro x hx
    exact ⟨hClosure (frontier_subset_closure hx),
      boundary_mem_exteriorAccessible D (gradient F1) ha1 x hx
        (hNon1 x (frontier_subset_closure hx))⟩
  have hΓT2 : frontier (D.carrier : Set X)⊆T2 := by
    intro x hx
    exact ⟨⟨hΓTy hx,hClosure (frontier_subset_closure hx)⟩,
      boundary_mem_exteriorAccessible D (gradient F2) ha2 x hx (hne2 x hx)⟩
  have hCT1 : C⊆T1 := fun x hx => ⟨hClosure (subset_closure (hCD hx)),hDAcc (hCD hx)⟩
  have hCT2 : C⊆T2 := fun x hx =>
    ⟨⟨hCTy hx,hClosure (subset_closure (hCD hx))⟩,hCAcc hx⟩
  have hgT1 : SmoothMetric T1 g0 :=
    ⟨fun i j => (hg0.1 i j).mono (subset_univ _),fun x _ => hg0.2 x (mem_univ x)⟩
  have hgT2 : SmoothMetric T2 g2 :=
    ⟨fun i j => (hg2.1 i j).mono (fun _ hx => hx.1.1),fun x hx => hg2.2 x hx.1.1⟩
  have hMO1 (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
        x∈T1 → divergenceCoeff g0 x i j=bE i j x := by
    filter_upwards [hBE i j] with x hx _hxT
    exact hx.symm
  have hMO2 (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
        x∈T2 → divergenceCoeff g2 x i j=bE i j x := by
    filter_upwards [hBE i j,ae_restrict_mem O.isOpen.measurableSet] with x hx hxO hxT
    have hxN : x∈N0 := by
      rcases hTySub hxT.1.1 with hN | hC'
      · exact hN
      · have hout : x∉closure (D.carrier : Set X) := by
          rw [hExterior] at hxO
          exact hxO.2
        exact False.elim (hout (subset_closure (hCD hC')))
    have hVal := hg2N hxN
    have hCoef : divergenceCoeff g2 x i j=divergenceCoeff g0 x i j := by
      simp only [divergenceCoeff,chartVolume,hVal]
    exact hCoef.trans hx.symm
  obtain ⟨H1,H2,hGG1,hGG2,_hMeas1,_hMeas2,hAgree⟩ :=
    exists_actual_superquadratic_DATA_paired_joined_greenGerms
      D Dhat O hn hClosure hExterior hFront hp γ1 γ2 (gradient F1) (gradient F2)
        hγ1 hγ2 ha1 ha2 (fun x hx => hNon1 x (frontier_subset_closure hx))
        hne2 hData bE hB hBsym T1 T2 hT1 hT2 inter_subset_left
        (fun _ hx => hx.1.2) inter_subset_right inter_subset_right hΓT1 hΓT2
        g0 g2 hgT1 hgT2 (fun x hx => hMD1 x hx.1)
        (fun x hx => hMDTy x ⟨hx.1,hx.2.1.1⟩) hMO1 hMO2
  let N := N0∩T1∩T2
  have hN : IsOpen N := (hN0.inter hT1).inter hT2
  have hΓN : frontier (D.carrier : Set X)⊆N :=
    fun x hx => ⟨⟨hΓN0 hx,hΓT1 hx⟩,hΓT2 hx⟩
  have hNN0 : N⊆N0 := fun _ hx => hx.1.1
  have hNT1 : N⊆T1 := fun _ hx => hx.1.2
  have hNT2 : N⊆T2 := inter_subset_right
  have hMetric1 : EqOn g0 (linearizedMetric p γ1 (gradient F1)) C := by
    intro x hx
    exact congrArg conductivityMetric (hAM1 (subset_closure (hCD hx)))
  have hG1N : GreenGerm N g0 H1 :=
    GreenGerm.restrict_congr_metric hT1 hN hNT1 hgT1 (fun _ _ => rfl) hGG1
  have hG2N : GreenGerm N g0 H2 :=
    GreenGerm.restrict_congr_metric hT2 hN hNT2 hgT2 (hg2N.mono hNN0) hGG2
  have hG1C : GreenGerm C (linearizedMetric p γ1 (gradient F1)) H1 :=
    GreenGerm.restrict_congr_metric hT1 hC hCT1 hgT1 hMetric1 hGG1
  have hG2C : GreenGerm C (linearizedMetric p γ2 (gradient F2)) H2 :=
    GreenGerm.restrict_congr_metric hT2 hC hCT2 hgT2 hg2C hGG2
  refine ⟨N,H1,H2,hN,hΓN,hNN0,?_,hΓN hP,hContact hP,hG1N,hG2N,hG1C,hG2C,?_⟩
  · exact ⟨fun i j => (hg0.1 i j).mono (subset_univ _),fun x _ => hg0.2 x (mem_univ x)⟩
  · intro q hq
    exact hAgree ⟨⟨⟨hq.1.1,hNT1 hq.1.2⟩,hNT2 hq.1.2⟩,
      ⟨⟨hq.2.1.1,hNT1 hq.2.1.2⟩,hNT2 hq.2.1.2⟩,hq.2.2⟩

end WeightedCalderon.PhysicalExterior
