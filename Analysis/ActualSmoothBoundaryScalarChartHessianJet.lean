module
public import ActualSmoothDomainScalarChartState
public import ActualSmoothDomainScalarChartLoadHolder
public import ActualSmoothDomainPrescribedGradientChartGeometry
public import ActualSmoothDomainPrescribedGradientChartCoefficients
public import ActualSmoothChartMatrixInfinity
public import ActualLocalSmoothNativeC1Matrix
public import ActualC1MatrixFirstCoordinateHolder
public import ActualNativeMatrixClosedQuadraticLowerBound
public import ActualFlatScalarLocalH2HolderJet
public import ActualNativeLocalH2GradientClassical
import Mathlib.Tactic
/-! The ORIGINAL scalar Dirichlet equation constructs a genuine full
same-exponent two-jet in a selected smooth boundary chart. The SAME chart
H10 state, scalar Jac*f, compact global native coefficient model, every
first-coordinate reading, ellipticity and Holder budget are constructed.
The true chart-gradient derivative is obtained from the actual H2 graph.
No scalar/gradient/Hessian/chart-PDE/model certificate and no Df is input.
Codex AI; Physical scalar chart/geometry and Root/native parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear WeightedCalderon.WeakProblem
open scoped ENNReal NNReal ContDiff Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

private theorem matrix_budgets
    (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : Fin (m+1)→Fin (m+1)→E→ℝ)
    (hg : ∀ i j,ContDiffOn ℝ 1 (g i j) K) (γ : ℝ≥0) (hγ : γ≤1) :
    ∃ (C : ℝ≥0) (Λ : ℝ),0≤Λ ∧
      (∀ i j,HolderOnWith C γ (g i j) K) ∧ ∀ y∈K,∀ i j,‖g i j y‖≤Λ := by
  classical
  have hEach (i j : Fin (m+1)) :=
    exists_actual_holder_bound_of_compact_convex_C1 K hK hConv (g i j) (hg i j) γ hγ
  choose C M hC hM using hEach
  let HC : ℝ≥0 := ∑ i,∑ j,C i j
  let HM : ℝ≥0 := ∑ i,∑ j,M i j
  have hCs (i j : Fin (m+1)) : C i j≤HC := by
    apply le_trans (Finset.single_le_sum (f := fun j => C i j)
      (fun j _ => show 0≤C i j from zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun i => ∑ j,C i j)
      (fun i _ => show 0≤(∑ j,C i j : ℝ≥0) from zero_le) (Finset.mem_univ i)
  have hMs (i j : Fin (m+1)) : M i j≤HM := by
    apply le_trans (Finset.single_le_sum (f := fun j => M i j)
      (fun j _ => show 0≤M i j from zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun i => ∑ j,M i j)
      (fun i _ => show 0≤(∑ j,M i j : ℝ≥0) from zero_le) (Finset.mem_univ i)
  refine ⟨HC,(HM : ℝ),HM.coe_nonneg,fun i j => (hC i j).mono_const (hCs i j),?_⟩
  intro y hy i j
  exact (hM i j y hy).trans (by exact_mod_cast hMs i j)

theorem exists_actual_smooth_boundary_chart_scalar_hessian_jet
    (D : SmoothBoundedDomain (m+1))
    {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2< m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (he : ContDiff ℝ ∞ (A.chart a))
    (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (P : Space (m+1)) (hP : P∈frontier (D.carrier : Set (Space (m+1))))
    (hPs : P∈(A.chart a).source)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => g x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1)→ℝ)
    (hf0 : (f0 : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : HolderOnWith M γ f (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        ⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ (r : ℝ) (Cg Ch : ℝ≥0) (G : Fin (m+1)→E→ℝ)
      (H : Fin (m+1)→Fin (m+1)→E→ℝ),
      0<r ∧ closedBall (A.chart a P) (2*r)⊆(A.chart a).target ∧
      (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      (∀ i,HolderOnWith Cg γ (G i) (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      (∀ i j,ContinuousOn (H i j) (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      (∀ i j,HolderOnWith Ch γ (H i j) (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      (∀ i,ContDiffOn ℝ 1 (G i) (HalfSpace.upper (m+1)∩ball (A.chart a P) r) ∧
        ∀ y∈HalfSpace.upper (m+1)∩ball (A.chart a P) r,HasFDerivAt (G i)
          (∑ j,H i j y • (EuclideanSpace.proj j : E→L[ℝ] ℝ)) y) ∧
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball (A.chart a P) r →
        chartGradientMap (A.chart a) y (WithLp.toLp 2 (fun i => G i y))=
          WithLp.toLp 2 (fun i => derivCoordCLM i U ((A.chart a).symm y)) := by
  classical
  obtain ⟨R,χ,ξ,hR,hP0,hTarget,hχSupp,hχOne,hξSupp,_hξOne,hCore,_hχRange,_hξRange⟩ :=
    exists_actual_boundary_chart_nested_flat_cutoffs A a P hP hPs
  let P0 := A.chart a P
  have hχTarget : tsupport χ.toFun⊆(A.chart a).target :=
    hχSupp.trans ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : 8*R≤16*R))).trans hTarget)
  have hξTarget : tsupport ξ.toFun⊆(A.chart a).target :=
    hξSupp.trans (ball_subset_closedBall.trans hTarget)
  obtain ⟨Z,Ct,Ft,_hZ,_hBase,hGradient,hCt,hFt,hEquation⟩ :=
    exists_actual_H10_chart_state_and_local_scalar_matrix_equation A a he hei B U f0 hWeak
      χ ξ hχTarget hξTarget hCore (ball P0 (4*R))
      (fun y hy => hχOne y (ball_subset_closedBall hy))
  let K := closure (HalfSpace.upper (m+1))∩closedBall P0 (4*R)
  have hK : IsCompact K := (isCompact_closedBall P0 (4*R)).of_isClosed_subset
    (isClosed_closure.inter isClosed_closedBall) (fun y hy => hy.2)
  have hConv : Convex ℝ K :=
    (HalfSpace.convex_upper (m+1)).closure.inter (convex_closedBall P0 (4*R))
  have hKt : K⊆(A.chart a).target := fun y hy =>
    hTarget ((closedBall_subset_closedBall (by linarith : 4*R≤16*R)) hy.2)
  have hClosedUpper (y : E) (hy : 0≤y (Fin.last m)) :
      y∈closure (HalfSpace.upper (m+1)) := by
    change y∈closure (PDE.Common.coordinateUpperHalfSpace
      (PDE.Common.lastIndex (n := m+1)))
    rw [PDE.Common.closure_coordinateUpperHalfSpace]
    exact hy
  have hSK : nativeClosedUpperBall P0 (4*R)⊆K :=
    fun y hy => ⟨hClosedUpper y hy.1,ball_subset_closedBall hy.2⟩
  obtain ⟨_α,_Λ,_KC,_hα,_hΛ,_hCoeff,hPos,_hCap,_hEll⟩ :=
    exists_actual_smooth_compact_chart_coefficient_budgets
      (A.chart a) he hei K hK hConv hKt g hg γ hγ1.le
  let At (i j : Fin (m+1)) (y : E) :=
    flattenedPrincipalCoefficientAt (A.chart a) (fun x r s => g x r s) y i j
  have hAt (i j : Fin (m+1)) : ContDiffOn ℝ ∞ (At i j) (A.chart a).target :=
    actual_smooth_chart_flattened_matrix_infty A a he hei _
      (fun r s => contDiffOn_univ.mp (hg.1 r s)) i j
  have hBAll : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set E),∀ i j,B i j x=g x i j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB i))
  have hBinv := actual_inverse_chart_source_predicate_ae A a
    (fun x => ∀ i j,B i j x=g x i j) hBAll
  have hCtK (i j : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈K → Ct i j y=At i j y := by
    filter_upwards [hCt,hBinv] with y hc hb hy
    have hyt := hKt hy
    rw [hc hyt i j,physicalPiolaMatrix_eq_flattened (A.chart a) (A.chart_contDiff a)]
    have hMatrix : (fun r s => B r s ((A.chart a).symm y))=g ((A.chart a).symm y) :=
      funext (fun r => funext (fun s => hb hyt r s))
    change flattenedPrincipalCoefficient _ _ (fun r s => B r s ((A.chart a).symm y)) i j=_
    rw [hMatrix]
    rfl
  have hBigBall : {y : E | 0≤y (Fin.last m)}∩ball P0 (4*(R/2))⊆K := by
    intro y hy
    refine ⟨hClosedUpper y hy.1,?_⟩
    have hd : dist y P0<4*(R/2) := hy.2
    change dist y P0≤4*R
    linarith
  obtain ⟨c,ag,An,CLip,CA,hc,hag,hLip,hJets,hBaseA,hUE,hClass,hModelTop,_hNative,hForm⟩ :=
    exists_actual_local_smooth_native_C1_matrix P0 (by positivity : 0<R/2)
      K (A.chart a).target hK hConv (A.chart a).open_target hKt hBigBall At hAt hPos
      γ hγ0 hγ1.le Ct hCtK
  let K1 := closedBall P0 (R/4)∩{y : E | 0≤y (Fin.last m)}
  have hK1 : IsCompact K1 := (isCompact_closedBall P0 (R/4)).of_isClosed_subset
    (isClosed_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous))
    inter_subset_left
  have hConvUpper : Convex ℝ {y : E | 0≤y (Fin.last m)} := by
    have hcu := (HalfSpace.convex_upper (m+1)).closure
    change Convex ℝ (closure (PDE.Common.coordinateUpperHalfSpace
      (PDE.Common.lastIndex (n := m+1)))) at hcu
    rw [PDE.Common.closure_coordinateUpperHalfSpace] at hcu
    exact hcu
  have hConv1 : Convex ℝ K1 := (convex_closedBall P0 (R/4)).inter hConvUpper
  have hScale : (R/2)/2=R/4 := by ring
  have hTop1 (i j : Fin (m+1)) :
      HolderOnWith CA γ (iteratedFDeriv ℝ 1 (ag i j)) K1 := by
    simpa only [hScale] using hModelTop i j
  obtain ⟨KD,hKD⟩ := exists_actual_C1_matrix_first_coordinate_holder
    K1 hK1 hConv1 ag hag hγ1.le hTop1
  obtain ⟨KA,Λ,hΛ,hKA,hBound⟩ := matrix_budgets
    K1 hK1 hConv1 ag (fun i j => (hag i j).contDiffOn) γ hγ1.le
  let Rf : ℝ := R/32
  have hRf : 0<Rf := by dsimp only [Rf]; positivity
  have hFlatK1 : nativeClosedUpperBall P0 (4*Rf)⊆K1 := by
    intro y hy
    refine ⟨?_,hy.1⟩
    have hd : dist y P0<4*Rf := hy.2
    change dist y P0≤R/4
    dsimp only [Rf] at hd
    linarith
  have hFlatK : nativeClosedUpperBall P0 (4*Rf)⊆K := by
    intro y hy
    refine ⟨hClosedUpper y hy.1,?_⟩
    have hd : dist y P0<4*Rf := hy.2
    change dist y P0≤4*R
    dsimp only [Rf] at hd
    linarith
  have hClassSmall (i j : Fin (m+1)) :
      EqOn (ag i j) (At i j) (nativeClosedUpperBall P0 (4*Rf)) := by
    intro y hy
    apply hClass i j
    refine ⟨?_,hy.1⟩
    have hd : dist y P0<4*Rf := hy.2
    change dist y P0≤R/2
    dsimp only [Rf] at hd
    linarith
  have hPosSmall : ∀ y∈nativeClosedUpperBall P0 (4*Rf),
      Matrix.PosDef (fun i j => ag i j y) := by
    intro y hy
    have hm : (fun i j => ag i j y)=(fun i j => At i j y) :=
      funext (fun i => funext (fun j => hClassSmall i j hy))
    rw [hm]
    exact hPos y (hFlatK hy)
  have hEllSmall : ∀ y∈nativeClosedUpperBall P0 (4*Rf),∀ ζ : Fin (m+1)→ℝ,
      c*∑ i,ζ i*ζ i≤∑ i,∑ j,ag i j y*ζ j*ζ i :=
    fun y hy => actual_native_matrix_closed_quadratic_lower_bound
      (fun i j => wkpBaseCoordinateCLM (An i j)) c hUE ag
      (fun i j => (hag i j).continuous) hBaseA y hy.1
  have hDa (k i j : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈nativeClosedUpperBall P0 (4*Rf) →
          wkpCoordinateCLM (singleDerivIndex (m+1) k) (An i j) y=PDE.partialDeriv k (ag i j) y := by
    filter_upwards [hJets i j (singleDerivIndex (m+1) k)] with y hy _
    simpa [PDE.iteratedPartialDeriv] using hy
  let ft (y : E) := |(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *f ((A.chart a).symm y)
  obtain ⟨KF,hKF,hFt⟩ := exists_actual_native_scalar_chart_load_holder
    A a he hei K hK hConv hKt (fun y hy => hy.1) f0 f hf0 Ft hFt
    hγ0 hγ1.le hf
  have hfFlat : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y∈ball P0 (4*Rf) → Ft y=ft y := by
    filter_upwards [hFt,ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet]
      with y hy hyUp hyBall
    apply hy
    apply hFlatK
    refine ⟨?_,hyBall⟩
    change 0≤y (PDE.Common.lastIndex (n := m+1))
    exact hyUp.le
  have hWeakFlat : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∉ball P0 (4*Rf) → baseCoordCLM V y=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (An i j))) Z V=
        ⟪Ft,baseCoordCLM V⟫_ℝ := by
    intro V hV
    have hVC : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∉closedBall P0 (R/2) → baseCoordCLM V y=0 := by
      filter_upwards [hV] with y hy hn
      apply hy
      intro hb
      apply hn
      have hd : dist y P0<4*Rf := hb
      change dist y P0≤R/2
      dsimp only [Rf] at hd
      linarith
    rw [hForm Z V hVC]
    apply hEquation V
    filter_upwards [hV] with y hy hn
    apply hy
    intro hb
    apply hn
    have hd : dist y P0<4*Rf := hb
    change dist y P0<4*R
    dsimp only [Rf] at hd
    linarith
  obtain ⟨W,hTrace,r,CG,CH,G,H,hr,hrRf,_hWBase,hGZ,hGW,hGC,hGH,hHC,hHH,hHAE,_hWWeak⟩ :=
    exists_actual_flat_scalar_local_H2_holder_jet hq2 hq P0 hP0 hRf hc hΛ hγ0 hγ1
      ag (fun i j => (hKA i j).mono hFlatK1) hPosSmall
      (fun y hy i j => hBound y (hFlatK1 hy) i j) hEllSmall
      An CLip hLip hBaseA hUE
      (fun k i j => PDE.partialDeriv k (ag i j)) hDa
      (fun k i j => (hKD k i j).mono hFlatK1)
      Z Ft ft hfFlat (hKF.mono hFlatK) hWeakFlat
  have hClassical := actual_native_local_H2_gradient_classical
    ((HalfSpace.isOpen_upper (m+1)).inter isOpen_ball) inter_subset_left
    W G H hGC hHC hGW hHAE
  have hr4 : r≤4*R := by dsimp only [Rf] at hrRf; linarith
  have hTargetSmall : closedBall P0 (2*r)⊆(A.chart a).target :=
    (closedBall_subset_closedBall (by dsimp only [Rf] at hrRf; linarith : 2*r≤16*R)).trans hTarget
  refine ⟨r,CG,CH,G,H,hr,hTargetSmall,hGC,hGH,hHC,hHH,hClassical,?_⟩
  have hGReadAll : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y∈ball P0 r → ∀ i,G i y=derivCoordCLM i Z y := by
    have hRows : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P0 r),
        ∀ i,G i y=derivCoordCLM i Z y := ae_all_iff.mpr hGZ
    have hRowsVolume := (ae_restrict_iff'
      ((HalfSpace.isOpen_upper (m+1)).inter isOpen_ball).measurableSet).mp hRows
    filter_upwards [ae_restrict_of_ae hRowsVolume,
      ae_restrict_mem (HalfSpace.measurableSet_upper (m+1))] with y hy hyUp hyBall
    exact hy ⟨hyUp,hyBall⟩
  filter_upwards [hGReadAll,hGradient,wkpGradientCLM_apply_ae
    (Z : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))] with y hgRead hgGrad hz hyBall
  have hTuple : WithLp.toLp 2 (fun i => G i y)=
      wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y := by
    ext i
    exact (hgRead hyBall i).trans (hz i).symm
  rw [hTuple]
  exact hgGrad ((ball_subset_ball hr4) hyBall)
end WeightedCalderon.CriticalRegularity
