module
public import SourcePhysicalVerticalValue
public import CompactPhysicalProjectedDatum
public import PhysicalInteriorBallGeometry
import Mathlib.Tactic

/-! Actual physical affine values PLUS chart-image containment of each complete physical ball.
A compact physical core constructs its own smooth compact scalar projected datum.
The real native normal cap is integrated from the true Sobolev Dirichlet trace.
Actual chart geometry places the complete physical ball in the domain and in the
same chart cylinder; actual QMP values are then Taylor expanded at this ball's
OWN physical centre. Constants precede all weak states, normal caps and centres.
No C1/Holder representative, value approximation or projection-linearity
certificate is supplied. Codex AI; imported proofs
are attributed in their respective source modules. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_physical_affine_value_and_geometry_bound
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (hE : ContDiff ℝ ∞ (fun x => A.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (Kphys : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆(A.chart a).source)
    (ηaff : ℝ) (hηaff : 0<ηaff) :
    ∃ (F : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (V : Set (EuclideanSpace ℝ (Fin (m+1)))),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ IsOpen V ∧ Kphys⊆V ∧
      (∀ x∈V,F=ᶠ[nhds x] (fun y =>
        f0 ((A.chart a).symm (joinTangentialNormal ((splitTangentialNormal ((A.chart a) y)).1,0))))) ∧
      ∃ δ Cscale r0 C B : ℝ,
        0<δ ∧ δ<1 ∧ 0<Cscale ∧ 0<r0 ∧ 1≤C ∧ 1≤B ∧
        ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
        (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) Ω] f0 →
        ∀ htrace : U-G∈wkp0SubmoduleOn,
        ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
          (hξ : tsupport ξ.toFun⊆(A.chart a).target)
          (K : Set (EuclideanSpace ℝ (Fin (m+1)))),
        K⊆(A.chart a).target →
        (∀ y∈K,ξ.toFun y=1) → (∀ y∈K,η.toFun y=1) →
        ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
        lowerOrderCLM (by omega : 1≤2) W=
          (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
            (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
            (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
        let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
        ∀ (z : EuclideanSpace ℝ (Fin m)) (rface amp : ℝ),
        0<rface → 0<amp →
        ball (joinTangentialNormal (z,0)) rface⊆K →
        (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) rface →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) y|≤δ*amp) →
        ∀ x∈Kphys,
        let t := (A.chart a) x (Fin.last m)
        let R := t/(4*C)
        0<t → R≤r0 → R≤amp/Cscale → t≤(rface/(4*B))/2 →
        dist (splitTangentialNormal ((A.chart a) x)).1 z<(rface/(4*B))/2 →
        closedBall x R⊆Ω ∧
        (∀ y∈closedBall x R,y∈(A.chart a).source ∧
          (A.chart a) y∈ball (joinTangentialNormal (z,0)) rface) ∧
        ∀ᵐ y ∂volume.restrict (ball x (R/2048)),
          ‖wkpBaseCoordinateCLM U y-F x-fderiv ℝ F x (y-x)‖≤ηaff*amp*R := by
  obtain ⟨F,V,hF,hFc,hV,hKV,hGerm⟩ :=
    exists_actual_compact_physical_projected_datum
      (fun x => A.chart a x) (fun y => (A.chart a).symm y) hE hEi f0 hf0 Kphys hKphys
  let Uroom := (A.chart a).source∩V
  have hRoom : IsOpen Uroom := (A.chart a).open_source.inter hV
  have hKRoom : Kphys⊆Uroom := fun x hx => ⟨hKsource hx,hKV hx⟩
  have hSide : ∀ y∈Uroom,y∈Ω↔0<(A.chart a) y (Fin.last m) :=
    fun y hy => A.chart_mem_iff_upper a y hy.1
  obtain ⟨r0,C,hr0,hC,hGeometry⟩ :=
    exists_uniform_compact_chart_physical_interior_ball
      (fun x => A.chart a x) (hE.of_le (by simp)) Kphys Uroom Ω
      hKphys hRoom hKRoom hSide
  have hCp : 0<C := lt_of_lt_of_le zero_lt_one hC
  let Aheight : ℝ := 10240*C
  have hAheight : 0<Aheight := by dsimp [Aheight]; positivity
  obtain ⟨δ,Cscale,hδ,hδ1,hCscale,hTolerance⟩ :=
    exists_uniform_ae_own_projected_affine_value_tolerance
      F hF hFc (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1))))
      Aheight ηaff hAheight hηaff
  obtain ⟨Bv,hBv,hVertical⟩ := exists_actual_source_physical_vertical_value_bound (m := m)
  obtain ⟨Bg,hBg,hChartBallGeometry⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  let B : ℝ := max Bv Bg
  have hB : 1≤B := hBv.trans (le_max_left _ _)
  have hBvp : 0<Bv := lt_of_lt_of_le zero_lt_one hBv
  have hBgp : 0<Bg := lt_of_lt_of_le zero_lt_one hBg
  refine ⟨F,V,hF,hFc,hV,hKV,hGerm,δ,Cscale,r0,C,B,hδ,hδ1,hCscale,hr0,hC,hB,?_⟩
  intro U G hG htrace ξ η hξ K hKt hξK hηK W hW0 hW H z rface amp hrface hamp hBall hNormal
    x hx t R ht hRroom hRscale htface hxface
  have hRpos : 0<R := by dsimp [R]; positivity
  have hρv : rface/(4*B)≤rface/(4*Bv) :=
    div_le_div_of_nonneg_left hrface.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_left Bv Bg) (by norm_num))
  have hρg : rface/(4*B)≤rface/(4*Bg) :=
    div_le_div_of_nonneg_left hrface.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right Bv Bg) (by norm_num))
  let r : ℝ := R/2048
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r≤R := by dsimp [r]; linarith
  have hGeometryX := hGeometry x hx t (rface/(4*B)) z rfl ht hRroom htface hxface
  have hBallΩ : closedBall x R⊆Ω := fun y hy => (hGeometryX.1 hy).1
  have hPhys := hVertical A a hEi f0 hf0 U G hG htrace ξ η hξ K hKt hξK hηK
    W hW0 hW z rface (δ*amp) hrface (mul_nonneg hδ.le hamp.le) hBall hNormal
  have hPhysFull : ∀ᵐ y ∂volume,y∈Ω → y∈(A.chart a).source →
      (dist (splitTangentialNormal ((A.chart a) y)).1 z<rface/(4*Bv) ∧
        0<(A.chart a) y (Fin.last m) ∧ (A.chart a) y (Fin.last m)≤rface/(4*Bv)) →
      |wkpBaseCoordinateCLM U y-
        f0 ((A.chart a).symm (joinTangentialNormal ((splitTangentialNormal ((A.chart a) y)).1,0)))|
        ≤(δ*amp)*(A.chart a) y (Fin.last m) := by
    apply (ae_restrict_iff' A.isOpen.measurableSet).mp
    simpa only [domainMeasure] using hPhys
  have hHeightEq : Aheight*r=5*t/4 := by
    dsimp [Aheight,r,R]
    field_simp [hCp.ne'] <;> ring
  have hValueF : ∀ᵐ y ∂volume.restrict (ball x r),
      ‖wkpBaseCoordinateCLM U y-
        F ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1)))) y)‖≤δ*amp*Aheight*r := by
    filter_upwards [ae_restrict_of_ae hPhysFull,ae_restrict_mem isOpen_ball.measurableSet]
      with y hy hyBall
    have hyR : y∈closedBall x R :=
      ball_subset_closedBall (ball_subset_ball hrR hyBall)
    have hyΩ := (hGeometryX.1 hyR).1
    have hySource := (hGeometryX.1 hyR).2.1
    have hyV := (hGeometryX.1 hyR).2.2
    have hyGeo := hGeometryX.2 y hyR
    have hv := hy hyΩ hySource
      ⟨hyGeo.1.trans_le hρv,hyGeo.2.2.2.1,hyGeo.2.2.2.2.trans hρv⟩
    have hFvalue := (hGerm y hyV).self_of_nhds
    have hh : |wkpBaseCoordinateCLM U y-F y|≤δ*amp*Aheight*r := by
      rw [hFvalue]
      calc
        _ ≤ (δ*amp)*(A.chart a) y (Fin.last m) := hv
        _ ≤ (δ*amp)*(5*t/4) :=
          mul_le_mul_of_nonneg_left hyGeo.2.2.1 (mul_nonneg hδ.le hamp.le)
        _ = δ*amp*Aheight*r := by rw [←hHeightEq]; ring
    simpa only [ContinuousLinearMap.id_apply,Real.norm_eq_abs] using hh
  have hAffine := hTolerance volume (wkpBaseCoordinateCLM U) x r amp hr hamp
    (hrR.trans hRscale) hValueF
  refine ⟨hBallΩ,?_,?_⟩
  · intro y hy
    have hyGeo := hGeometryX.2 y hy
    have hNormal : |(A.chart a) y (Fin.last m)|≤rface/(4*Bg) := by
      rw [abs_of_pos hyGeo.2.2.2.1]
      exact hyGeo.2.2.2.2.trans hρg
    have hh := hChartBallGeometry z (splitTangentialNormal ((A.chart a) y)).1
      rface ((A.chart a) y (Fin.last m)) hrface
      (hyGeo.1.trans_le hρg) hNormal
    have hJoin : joinCoordinate (Fin.last m)
        ((splitTangentialNormal ((A.chart a) y)).1,(A.chart a) y (Fin.last m))=(A.chart a) y := by
      rw [joinCoordinate_last_eq_tangential_normal]
      exact join_splitTangentialNormal ((A.chart a) y)
    refine ⟨(hGeometryX.1 hy).2.1,?_⟩
    simpa only [hJoin,joinCoordinate_last_eq_tangential_normal,Metric.mem_ball] using hh
  filter_upwards [hAffine] with y hy
  have hh : ‖wkpBaseCoordinateCLM U y-F x-fderiv ℝ F x (y-x)‖≤ηaff*amp*r := by
    simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_id] using hy
  exact hh.trans (mul_le_mul_of_nonneg_left hrR (mul_nonneg hηaff.le hamp.le))

end WeightedCalderon.CriticalRegularity
