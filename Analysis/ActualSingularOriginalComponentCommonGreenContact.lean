module
public import ActualSingularDataJoinedGreenPair
public import ActualOriginalJoinedRegularMetricRoom
public import ActualCommonOriginalConductivityCollar
public import ActualOriginalRegularComponentMetric
/-! Natural common-contact extraction from the SAME-Q singular paired source.
The first noncritical original component is genuinely the whole connected D;
both kernels restrict to the true second component and one common collar.
No Green/source/potential certificate is supplied. The stronger parent retains
both full constrained forms. Codex AI; the
attributed actual original-metric and singular paired-source proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SingularSource WeightedCalderon.ConductivityMetric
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

theorem exists_actual_singular_original_component_common_green_contact
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1) (hp : 1<p) (hp2 : p<2)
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
    (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
    (hRelative1 : ContDiffOn ℝ ∞ F1
      (closure (D.carrier : Set X)∩{x | gradient F1 x≠0}))
    (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
    (hRelative2 : ContDiffOn ℝ ∞ F2
      (closure (D.carrier : Set X)∩{x | gradient F2 x≠0}))
    (hNon1 : ∀ x∈closure (D.carrier : Set X),gradient F1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),gradient F2 x≠0)
    (hData : actualSingularDataForm D hp hp2 γ1 (gradient F1) hγ1 ha1
        (fun x hx => hNon1 x (frontier_subset_closure hx)) =
      actualSingularDataForm D hp hp2 γ2 (gradient F2) hγ2 ha2 hne2)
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
  have hBSym : AESymmetricCoefficient bE := by
    intro i j
    filter_upwards [hBE i j,hBE j i] with x hij hji
    exact hij.trans ((divergenceCoeff_symm hg0 (mem_univ x) i j).trans hji.symm)
  have hCO1 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈univ → bE i j x=divergenceCoeff g0 x i j :=
    fun i j => (hBE i j).mono (fun _ hx _ => hx)
  have hCO2 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈N0 → bE i j x=divergenceCoeff g0 x i j :=
    fun i j => (hBE i j).mono (fun _ hx _ => hx)
  obtain ⟨G1,he1,G2,he2,hPair⟩ :=
    exists_actual_singular_DATA_common_exterior_original_green_pair
      D Dhat O hClosure hExterior hFront hp hp2 hn γ1 γ2 (gradient F1) (gradient F2)
      hγ1 hγ2 ha1 ha2
      (fun x hx => hNon1 x (frontier_subset_closure hx)) hne2 hData
      F1 F2 hF1 hF2 hweak1 hweak2 hRelative1 hRelative2
      (fun _ _ => rfl) (fun _ _ => rfl)
      seed seed hSeed hSeed (hNon1 seed (subset_closure hSeed)) hNonSeed
      g0 hg0 univ N0 isOpen_univ hN0 (subset_univ _) hΓN0
      (fun x hx => hMD1 x hx.1) hMD2 bE hB hBSym hCO1 hCO2
  obtain ⟨_hFull1,_hFull2,_hGraph,R1,R2,cover1,cover2,hKernels⟩ := hPair
  obtain ⟨_hMeas1,_hMeas2,_hSym1,_hSym2,T1,T2,Np,gT1,gT2,
      hΓNp,hNp1,hNp2,hC1T1,hC2T2,_hT1D,_hT2D,hgT1,hgT2,
      hOriginal1,hOriginal2,hCollar1,hCollar2,hGG1,hGG2,hAgree⟩ := hKernels
  have hRegular1 : (D.carrier : Set X)∩{x | gradient F1 x≠0}=(D.carrier : Set X) :=
    inter_eq_left.mpr (fun x hx => hNon1 x (subset_closure hx))
  have hFill : connectedComponentIn
      ((D.carrier : Set X)∩{x | gradient F1 x≠0}) seed=D.carrier := by
    rw [hRegular1]
    exact D.connected.2.connectedComponentIn hSeed
  rw [hFill] at hC1T1 hOriginal1
  obtain ⟨hC,_hConn,_hSeedC,hCS,_hRest⟩ :=
    actual_original_regular_component_metric_and_PDE
      D hn hp γ2 F2 hγ2 hF2 hweak2 hRelative2 seed hSeed hNonSeed
  have hCD : C⊆D.carrier := hCS.trans inter_subset_left
  let H1 : X×X→ℝ := (fun {K : X×X→ℝ} (_ : GreenGerm (T1 : Set X) gT1 K) => K) hGG1
  let H2 : X×X→ℝ := (fun {K : X×X→ℝ} (_ : GreenGerm (T2 : Set X) gT2 K) => K) hGG2
  let N := N0∩(Np : Set X)
  have hN : IsOpen N := hN0.inter Np.isOpen
  have hΓN : frontier (D.carrier : Set X)⊆N :=
    fun x hx => ⟨hΓN0 hx,hΓNp hx⟩
  have hNT1 : N⊆T1 := fun _ hx => hNp1 hx.2
  have hNT2 : N⊆T2 := fun _ hx => hNp2 hx.2
  refine ⟨N,H1,H2,hN,hΓN,inter_subset_left,?_,hΓN hP,hContact hP,?_,?_,?_,?_,?_⟩
  · exact ⟨fun i j => (hg0.1 i j).mono (subset_univ _),
      fun x _ => hg0.2 x (mem_univ x)⟩
  · exact GreenGerm.restrict_congr_metric T1.isOpen hN hNT1 hgT1
      (fun x hx => hCollar1 hx.2) hGG1
  · exact GreenGerm.restrict_congr_metric T2.isOpen hN hNT2 hgT2
      (fun x hx => hCollar2 hx.2) hGG2
  · exact GreenGerm.restrict_congr_metric T1.isOpen hC (hCD.trans hC1T1) hgT1
      (hOriginal1.mono hCD) hGG1
  · exact GreenGerm.restrict_congr_metric T2.isOpen hC hC2T2 hgT2 hOriginal2 hGG2
  · intro q hq
    exact hAgree ⟨⟨⟨hq.1.1,hNT1 hq.1.2⟩,hNT2 hq.1.2⟩,
      ⟨⟨hq.2.1.1,hNT1 hq.2.1.2⟩,hNT2 hq.2.1.2⟩,hq.2.2⟩

end WeightedCalderon.PhysicalExterior
