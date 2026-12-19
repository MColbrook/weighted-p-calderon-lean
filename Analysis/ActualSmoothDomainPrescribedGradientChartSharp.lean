module
public import ActualSmoothDomainPrescribedGradientChartState
public import ActualSmoothDomainPrescribedGradientFlatEntry
public import ActualSmoothDomainPrescribedGradientChartGeometry
public import ActualSmoothDomainPrescribedGradientChartCoefficients
public import ActualSmoothDomainPrescribedGradientPiolaHolder
public import ChartSourceAEBounds
import Mathlib.Tactic
/-! The actual original matrix PDE gives a sharp Holder gradient in a genuine
smooth boundary chart. Nested rooms/cutoffs, the zero-trace chart state,
all Piola coefficient/load representatives and all quantitative flat hypotheses
are constructed from the original data. The final field reconstructs the SAME
physical weak gradient. No chart PDE, gradient, Holder or ellipticity
certificate is supplied. Attributed native chart and sharp flat proofs reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal ContDiff Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_boundary_chart_prescribed_gradient
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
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
    (F : Fin (m+1) → DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Fin (m+1) → Space (m+1) → ℝ)
    (hF : ∀ i,(F i : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f i)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : ∀ i,HolderOnWith M γ (f i) (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        -(∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)) :
    ∃ (r : ℝ) (C : ℝ≥0) (G : Fin (m+1) → Space (m+1) → ℝ),
      0<r ∧ closedBall (A.chart a P) (2*r)⊆(A.chart a).target ∧
      (∀ i,ContinuousOn (G i)
        (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      (∀ i,HolderOnWith C γ (G i)
        (closure (HalfSpace.upper (m+1)∩ball (A.chart a P) r))) ∧
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball (A.chart a P) r →
        chartGradientMap (A.chart a) y (WithLp.toLp 2 (fun i => G i y))=
          WithLp.toLp 2 (fun i => derivCoordCLM i U ((A.chart a).symm y)) := by
  classical
  letI : Fact (0< m+1) := ⟨by omega⟩
  obtain ⟨R,χ,ξ,hR,hP0,hTarget,hχSupp,hχOne,hξSupp,hξOne,hCore,hχRange,hξRange⟩ :=
    exists_actual_boundary_chart_nested_flat_cutoffs A a P hP hPs
  let P0 := A.chart a P
  have hχTarget : tsupport χ.toFun⊆(A.chart a).target :=
    hχSupp.trans ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : 8*R≤16*R))).trans hTarget)
  have hξTarget : tsupport ξ.toFun⊆(A.chart a).target :=
    hξSupp.trans (ball_subset_closedBall.trans hTarget)
  obtain ⟨Z,Ct,Ft,hZ,hBase,hGradient,hCt,hFt,hEquation⟩ :=
    exists_actual_H10_chart_state_and_local_matrix_equation A a he hei B U F hWeak
      χ ξ hχTarget hξTarget hCore (ball P0 (4*R))
      (fun y hy => hχOne y (ball_subset_closedBall hy))
  let K := closure (HalfSpace.upper (m+1))∩closedBall P0 (4*R)
  have hK : IsCompact K := (isCompact_closedBall P0 (4*R)).of_isClosed_subset
    (isClosed_closure.inter isClosed_closedBall) (fun y hy => hy.2)
  have hConv : Convex ℝ K :=
    (HalfSpace.convex_upper (m+1)).closure.inter (convex_closedBall P0 (4*R))
  have hKt : K⊆(A.chart a).target := fun y hy =>
    hTarget ((closedBall_subset_closedBall (by linarith : 4*R≤16*R)) hy.2)
  have hSK : nativeClosedUpperBall P0 (4*R)⊆K := by
    intro y hy
    refine ⟨?_,ball_subset_closedBall hy.2⟩
    change y∈closure (PDE.Common.coordinateUpperHalfSpace
      (PDE.Common.lastIndex (n := m+1)))
    rw [PDE.Common.closure_coordinateUpperHalfSpace]
    exact hy.1
  have hMap : MapsTo (fun y => (A.chart a).symm y) K
      (closure (D.carrier : Set (Space (m+1)))) :=
    fun y hy => actual_boundary_chart_inverse_maps_closed_upper_to_closure A a (hKt hy) hy.1
  obtain ⟨α,Λ,KC,hα,hΛ,hCoeff,hPos,hCap,hEll⟩ :=
    exists_actual_smooth_compact_chart_coefficient_budgets (A.chart a) he hei
      K hK hConv hKt g hg γ hγ1.le
  obtain ⟨MC,hForce⟩ := exists_actual_piola_vector_holder (A.chart a) he hei
    K (closure (D.carrier : Set (Space (m+1)))) hK hConv hKt D.bounded.isCompact_closure
      hMap f hγ0 hγ1.le hf
  let At (i j : Fin (m+1)) (y : Space (m+1)) : ℝ :=
    flattenedPrincipalCoefficientAt (A.chart a) (fun x r s => g x r s) y i j
  let ft (i : Fin (m+1)) (y : Space (m+1)) : ℝ :=
    -(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => f j x)) y) i
  have hBAll : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i j,B i j x=g x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hB i)
  have hFAll : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i,F i x=f i x := ae_all_iff.mpr hF
  have hBinv := actual_inverse_chart_source_predicate_ae A a
    (fun x => ∀ i j,B i j x=g x i j) hBAll
  have hFinv := actual_inverse_chart_source_predicate_ae A a
    (fun x => ∀ i,F i x=f i x) hFAll
  have hCtRep (i j : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈nativeClosedUpperBall P0 (4*R) → Ct i j y=At i j y := by
    filter_upwards [hCt,hBinv] with y hc hb hy
    have hyt := hKt (hSK hy)
    rw [hc hyt i j,physicalPiolaMatrix_eq_flattened (A.chart a) (A.chart_contDiff a)]
    have hMatrix : (fun r s => B r s ((A.chart a).symm y))=g ((A.chart a).symm y) :=
      funext fun r => funext fun s => hb hyt r s
    change flattenedPrincipalCoefficient _ _ (fun r s => B r s ((A.chart a).symm y)) i j=_
    rw [hMatrix]
    rfl
  have hFtRep (i : Fin (m+1)) :
      ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈nativeClosedUpperBall P0 (4*R) → (-Ft i : DerivLp (m+1) 2 _) y=ft i y := by
    filter_upwards [hFt,hFinv,Lp.coeFn_neg (Ft i)] with y ht hfInv hneg hy
    have hyt := hKt (hSK hy)
    have hySupp : y∈tsupport χ.toFun := subset_tsupport χ.toFun (by
      change χ.toFun y≠0
      rw [hχOne y (hSK hy).2]
      norm_num)
    rw [hneg]
    change -(Ft i y)=ft i y
    rw [ht hySupp i]
    have hTuple : WithLp.toLp 2 (fun j => F j ((A.chart a).symm y))=
        WithLp.toLp 2 (fun j => f j ((A.chart a).symm y)) :=
      congrArg (WithLp.toLp 2) (funext fun j => hfInv hyt j)
    dsimp only [ft,piolaTransform]
    rw [hTuple]
  have hForceNeg (i : Fin (m+1)) :
      HolderOnWith MC γ (ft i) (nativeClosedUpperBall P0 (4*R)) := by
    intro x hx y hy
    simpa only [ft,edist_neg_neg] using hForce i x (hSK hx) y (hSK hy)
  have hWeakFlat : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator Ct) Z V=
        ∑ i,⟪-Ft i,derivCoordCLM i V⟫_ℝ := by
    intro V hV
    simpa only [inner_neg_left,Finset.sum_neg_distrib] using hEquation V hV
  obtain ⟨r,C,G,hr,hrR,hGCont,hGRead,hGHolder⟩ :=
    exists_actual_flat_closed_gradient_of_local_representatives hq2 hq P0 hP0 hR hα hΛ
      hγ0 hγ1 At (fun i j => (hCoeff i j).mono hSK)
      (fun y hy => hPos y (hSK hy)) (fun y hy i j => hCap y (hSK hy) i j)
      (fun y hy v => hEll y (hSK hy) v) Ct hCtRep Z (fun i => -Ft i) ft
      hFtRep hForceNeg hWeakFlat
  have hr4 : r≤4*R := hrR.trans (by linarith)
  have hTargetSmall : closedBall P0 (2*r)⊆(A.chart a).target :=
    (closedBall_subset_closedBall (by linarith : 2*r≤16*R)).trans hTarget
  refine ⟨r,C,G,hr,hTargetSmall,hGCont,hGHolder,?_⟩
  have hGReadAll : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y∈ball P0 r → ∀ i,G i y=derivCoordCLM i Z y := by
    have hRows : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P0 r),
        ∀ i,G i y=derivCoordCLM i Z y :=
      ae_all_iff.mpr hGRead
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
