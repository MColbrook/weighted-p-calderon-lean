module
public import ActualSingularPairedPhysicalSources
public import ActualSingularPairedSelectedGreen
public import ActualPairedSelectedGreenOriginalGauge
public import PhysicalExteriorFaceReindex
/-! Actual singular whole quadratic DATA construct the entire paired physical geometry,
SAME selected measured Green functions and the composed physical map, then
give local equality of the actual original smooth collar scalars and weights.
No atlas/flow/width/chart/map/source/kernel or isometry is supplied.
Actual smooth collar models, true compact-test PDE and original Cauchy data
remain explicit until the source-only model adapter is applied.
Codex AI; attributed actual source geometry, selected
Green factories, native pole frame/annular continuation and full source
Lemma 6.2 proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Metric CalderonN MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.ExteriorHilbert
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (0 < m+1)] [NeZero (m+1)] [Fact (1 ≤ ENNReal.ofReal p)]
local notation "Y" => Space (m+1)

theorem exists_actual_singular_DATA_local_original_agreement
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) (hp : 1<p) (hp2 : p<2)
    (γ1 γ2 : Y→ℝ) (a1 a2 : Y→Y)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set Y)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set Y)))
    (hne1 : ∀ x∈frontier (D.carrier : Set Y),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set Y),a2 x≠0)
    (hData : actualSingularDataForm D hp hp2 γ1 a1 hγ1 ha1 hne1 =
      actualSingularDataForm D hp hp2 γ2 a2 hγ2 ha2 hne2)
    (U : Set Y) (hU : IsOpen U) (hΓU : frontier (D.carrier : Set Y)⊆U)
    (A1 A2 : MetricField (m+1))
    (hA1 : SmoothMetric univ A1) (hA2 : SmoothMetric univ A2)
    (hMatch1 : EqOn A1 (fun x i j => LinearizedLocal.coefficient p γ1 a1 i j x)
      ((D.carrier : Set Y)∩U))
    (hMatch2 : EqOn A2 (fun x i j => LinearizedLocal.coefficient p γ2 a2 i j x)
      ((D.carrier : Set Y)∩U))
    (u1 u2 : Y→ℝ)
    (hγ1U : ContDiffOn ℝ ∞ γ1 U) (hγ2U : ContDiffOn ℝ ∞ γ2 U)
    (hu1 : ContDiffOn ℝ ∞ u1 U) (hu2 : ContDiffOn ℝ ∞ u2 U)
    (hγ1pos : ∀ x∈U,0<γ1 x) (hγ2pos : ∀ x∈U,0<γ2 x)
    (hnu1 : ∀ x∈U,gradient u1 x≠0) (hnu2 : ∀ x∈U,gradient u2 x≠0)
    (hRead1 : EqOn (gradient u1) a1 (U∩(D.carrier : Set Y)))
    (hRead2 : EqOn (gradient u2) a2 (U∩(D.carrier : Set Y)))
    (heq1 : ∀ φ : SmoothTest ⟨U∩(D.carrier : Set Y),hU.inter D.carrier.isOpen⟩,
      (∫ x : Y,⟪flux p (γ1 x) (gradient u1 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0)
    (heq2 : ∀ φ : SmoothTest ⟨U∩(D.carrier : Set Y),hU.inter D.carrier.isOpen⟩,
      (∫ x : Y,⟪flux p (γ2 x) (gradient u2 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0)
    (hDir : EqOn u1 u2 (U∩frontier (D.carrier : Set Y)))
    (hFlux : EqOn (originalNonlinearNormalFlux D p γ1 u1)
      (originalNonlinearNormalFlux D p γ2 u2) (U∩frontier (D.carrier : Set Y))) :
    ∀ P∈frontier (D.carrier : Set Y),∃ V : Set Y,
      IsOpen V ∧ P∈V ∧ V⊆U ∧ IsConnected (V∩(D.carrier : Set Y)) ∧
      EqOn u1 u2 (V∩(D.carrier : Set Y)) ∧
      EqOn γ1 γ2 (V∩(D.carrier : Set Y)) := by
  let g1 := conductivityMetricField A1
  let g2 := conductivityMetricField A2
  have hg1 : SmoothMetric univ g1 := smoothMetric_conductivity A1 hA1.1 hA1.2
  have hGeom := exists_actual_singular_DATA_paired_physical_sources
    D hn hp hp2 γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2 hne1 hne2 hData U U hU hU A1 A2 hA1 hA2
      hMatch1 hMatch2 hΓU hΓU U hU hΓU
  obtain ⟨B,he,hs,r1,r2,F1,F2,δ,hGeom⟩ := hGeom
  obtain ⟨hr1,hr2,hδ,hF1,hF2,Pairs,hGeom⟩ := hGeom
  obtain ⟨hCover,hOpen1,hOpen2,H1,H2,hH1,hH2,hSides,Φ,L,hGeom⟩ := hGeom
  obtain ⟨hΦS,hΦT,hΦ,hΦi,hPhiSub1,hPhiSub2,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut1,hOut2,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront1,hFront2,hS1,hS2,hDis1,hDis2,Dhat1,Dhat2,hGeom⟩ := hGeom
  obtain ⟨hDhat1,hDhat2,hDCl1,hDCl2,hDSub1,hDSub2,
    hDExt1,hDExt2,hDFront1,hDFront2,B1,B2,hGeom⟩ := hGeom
  obtain ⟨C1,C2,hC1,hC2,hP1,hP2,W,G,hGeom⟩ := hGeom
  obtain ⟨hW,hKW,hWT,hG,hInverse,hOriginal,hΓPhi,hΓW,hOriginal1,hOriginal2,
    hMetricPhi,hMetricL,b1,b2,hRep1,hRep2,hSym1,hSym2,hB1,hB2,
    J,hJBound,hJGraph,hJTrace,hMetricLoad,hJEnergy⟩ := hGeom
  letI : Boundary.C1ExtensionAtlas (m+1) L.source := B1
  letI : Boundary.C1ExtensionAtlas (m+1) L.target := B2
  obtain ⟨J',hJ'⟩ :=
    exists_partial_dirichlet_pullback_equiv_of_face_equalities
      L (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb
      _ _ (frontier (Dhat1.carrier : Set Y)) (frontier (Dhat2.carrier : Set Y))
      hDFront1.symm hDFront2.symm J
      (hJBound (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb)
  have hB1' : IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩
      (frontier (Dhat1.carrier : Set Y)) b1) := by
    rw [hDFront1]
    exact hB1
  have hΓhat1 : frontier (Dhat1.carrier : Set Y)⊆frontier L.source := by
    rw [hFront1,hDFront1]
    exact subset_union_right
  have hΓhat2 : frontier (Dhat2.carrier : Set Y)⊆frontier L.target := by
    rw [hFront2,hDFront2]
    exact subset_union_right
  have hΓS : frontier (D.carrier : Set Y)⊆frontier L.source := by
    rw [hFront1]
    exact subset_union_left
  have hΓT : frontier (D.carrier : Set Y)⊆frontier L.target := by
    rw [hFront2]
    exact subset_union_left
  have hO1 : L.source⊆Dhat1.carrier := by
    rw [←hDExt1]
    exact sdiff_subset
  have hO2 : L.target⊆Dhat2.carrier := by
    rw [←hDExt2]
    exact sdiff_subset
  have hCD1 : ∀ x∈(D.carrier : Set Y)∩Φ.source,∀ i j,
      divergenceCoeff g1 x i j=LinearizedLocal.coefficient p γ1 a1 i j x :=
    fun x hx i j => congrFun (congrFun (hOriginal1 ⟨hx.2,hx.1⟩) i) j
  have hCD2 : ∀ x∈(D.carrier : Set Y)∩W,∀ i j,
      divergenceCoeff G x i j=LinearizedLocal.coefficient p γ2 a2 i j x :=
    fun x hx i j => congrFun (congrFun (hOriginal2 ⟨hx.2,hx.1⟩) i) j
  obtain ⟨hB2',GG1,he1,GG2,he2,hCritical1,hFull1,hCritical2,hFull2,α1,hEll1,α2,hEll2,δ1,δ2,W1,W2,
    hW1,hW2,hδ1,hδ2,hΓW1,hΓW2,hWU1,hWU2,hM1,hM2,hMM1,hMM2,
    w1,w2,T,N1,N2,hT,hTi,hN1,hN2,hStates,hKernel⟩ :=
    exists_actual_singular_DATA_paired_selected_metric_green
      D Dhat1 Dhat2 hp hp2 γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2 hne1 hne2 hData
      L hL hLi hLTb hΓhat1 hΓhat2 hO1 hO2 hΓS hΓT hLFix J' hJ'
      g1 G hg1 hG hMetricL b1 b2 hRep1 hRep2 hB1'
      hDCl1 hDCl2 hDExt1.symm hDExt2.symm
      (by simpa only [←hDFront1] using hFront1)
      (by simpa only [←hDFront2] using hFront2)
      Φ.source W Φ.open_source hW hΓPhi hΓW hCD1 hCD2 hSym1 hSym2
  intro P hP
  let R := U∩(Φ.source∩W)
  have hR : IsOpen R := hU.inter (Φ.open_source.inter hW)
  have hPR : P∈R := ⟨hΓU hP,hΓPhi hP,hΓW hP⟩
  have hRU : R⊆U := inter_subset_left
  have hRCD1 : ∀ x∈R∩(D.carrier : Set Y),∀ i j,
      divergenceCoeff g1 x i j=LinearizedLocal.coefficient p γ1 (gradient u1) i j x := by
    intro x hx i j
    rw [hCD1 x ⟨hx.2,hx.1.2.1⟩ i j]
    simp only [LinearizedLocal.coefficient,hRead1 ⟨hx.1.1,hx.2⟩]
  have hRCD2 : ∀ x∈R∩(D.carrier : Set Y),∀ i j,
      divergenceCoeff G x i j=LinearizedLocal.coefficient p γ2 (gradient u2) i j x := by
    intro x hx i j
    rw [hCD2 x ⟨hx.2,hx.1.2.2⟩ i j]
    simp only [LinearizedLocal.coefficient,hRead2 ⟨hx.1.1,hx.2⟩]
  have hTest1 (φ : SmoothTest ⟨R∩(D.carrier : Set Y),hR.inter D.carrier.isOpen⟩) :
      (∫ x : Y,⟪flux p (γ1 x) (gradient u1 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0 := by
    let ψ : SmoothTest ⟨U∩(D.carrier : Set Y),hU.inter D.carrier.isOpen⟩ :=
      ⟨φ,φ.contDiff,φ.hasCompactSupport,
        φ.tsupport_subset.trans (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩
    exact heq1 ψ
  have hTest2 (φ : SmoothTest ⟨R∩(D.carrier : Set Y),hR.inter D.carrier.isOpen⟩) :
      (∫ x : Y,⟪flux p (γ2 x) (gradient u2 x),gradient (φ : Y→ℝ) x⟫_ℝ)=0 := by
    let ψ : SmoothTest ⟨U∩(D.carrier : Set Y),hU.inter D.carrier.isOpen⟩ :=
      ⟨φ,φ.contDiff,φ.hasCompactSupport,
        φ.tsupport_subset.trans (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩
    exact heq2 ψ
  obtain ⟨F,V,hF,hFi,hFM,hV,hPV,hVR,hConn,hId,hUs,hGs⟩ :=
    exists_actual_paired_selected_green_original_boundary_gauge
      (by omega) D Dhat1 Dhat2 g1 G hg1 hG hEll1 hEll2 _ _ W1 W2 w1 w2 L Φ
      hDExt1.symm (by simpa only [←hDFront1] using hFront1) hMetricL
      hΦ hΦi (fun x hx => (hClEq (subset_closure hx)).symm) hKernel
      P hP (hΓPhi hP) hPhiFix
      (fun x hx => (hPhiSide x hx.1).2 hx.2)
      p (by linarith) R hR hPR γ1 γ2 u1 u2
      (hγ1U.mono hRU) (hγ2U.mono hRU) (hu1.mono hRU) (hu2.mono hRU)
      (fun x hx => hγ1pos x hx.1) (fun x hx => hγ2pos x hx.1)
      (fun x hx => hnu1 x hx.1) (fun x hx => hnu2 x hx.1)
      hTest1 hTest2 hRCD1 hRCD2
      (fun x hx => hDir ⟨hx.1.1,hx.2⟩)
      (fun x hx => hFlux ⟨hx.1.1,hx.2⟩)
  exact ⟨V,hV,hPV,(hVR.trans inter_subset_right).trans hRU,hConn,hUs,hGs⟩

end WeightedCalderon.PhysicalExterior
