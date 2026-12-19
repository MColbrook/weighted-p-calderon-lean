module
public import SourcePhysicalLocalGradientCap
public import PhysicalInteriorBallGeometry
public import NativeHalfspaceVerticalValue
public import ProjectedDatumCoreGeometry

/-! Actual source boundary component caps CONSTRUCT the physical interior
ball and its genuine local physical weak-gradient cap, uniformly before states.
The compact physical core E.symm''K, chart room, full cylinder geometry and
actual weak-gradient AE transport are all derived. The physical projection
remains nonlinear; only the flat chart projection is a linear map.
Codex AI; reuses the accepted actual geometry and
source matching/transport proofs. No physical ball/cap certificate is supplied. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_boundary_local_ball_and_cap_budget
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K⊆(A.chart a).target) :
    ∃ r0 Cgeo Dlocal cRoom : ℝ, 0 < r0 ∧ r0 ≤ 1 ∧ 1 ≤ Cgeo ∧
      0 < Dlocal ∧ 1 ≤ Dlocal ∧ 0 < cRoom ∧ cRoom ≤ 1 ∧
      ∀ (hΩb : Bornology.IsBounded Ω)
      (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
      (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
      (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
      (hξ : tsupport ξ.toFun⊆(A.chart a).target),
      (∀ y∈K,ξ.toFun=ᶠ[nhds y] 1) →
      (∀ y∈K,η.toFun=ᶠ[nhds y] 1) →
      ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
          (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
          WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
      let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
      ∀ amp : ℝ, 0 ≤ amp →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ), 0 < R → R ≤ r0 →
      ball (joinTangentialNormal (z,0)) (4*R) ⊆ K →
      (∀ i, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) (4*R) →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp) →
      ∀ y ∈ ball (joinTangentialNormal (z,0)) (cRoom*R), 0 < y (Fin.last m) →
        closedBall ((A.chart a).symm y) (y (Fin.last m)/(4*Cgeo)) ⊆ Ω ∧
        ∀ᵐ x ∂domainMeasure (m+1)
          (ball ((A.chart a).symm y) (y (Fin.last m)/(4*Cgeo))),
          ‖wkpGradientCLM U x‖ ≤ Dlocal*amp := by
  classical
  let Kphys := (fun y => (A.chart a).symm y) '' K
  have hKphys : IsCompact Kphys := hK.image (A.chart_symm_contDiff a).continuous
  have hKsource : Kphys ⊆ (A.chart a).source := by
    rintro x ⟨y,hy,rfl⟩
    exact (A.chart a).map_target (hKt hy)
  have hSide : ∀ x ∈ (A.chart a).source, x ∈ Ω ↔ 0 < (A.chart a) x (Fin.last m) := by
    intro x hx
    exact A.chart_mem_iff_upper a x hx
  obtain ⟨rgeom,Cgeo,hrgeom,hCgeo,hGeometry⟩ :=
    exists_uniform_compact_chart_physical_interior_ball (fun x => (A.chart a) x)
      (A.chart_contDiff a) Kphys (A.chart a).source Ω hKphys (A.chart a).open_source hKsource hSide
  obtain ⟨Dlocal,hDlocal,hDlocal1,hCap⟩ :=
    exists_actual_source_physical_local_gradient_cap A a K hK hKt
  obtain ⟨Bj,hBj,hCylinder⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  have hBjp : 0 < Bj := zero_lt_one.trans_le hBj
  obtain ⟨Pflat,hFlat⟩ := exists_actual_zero_normal_projection_clm (m := m)
  let Cπ : ℝ := max ‖Pflat‖ 1
  have hCπ1 : 1 ≤ Cπ := le_max_right _ _
  have hCπ : 0 < Cπ := zero_lt_one.trans_le hCπ1
  let cRoom : ℝ := 1/(16*Bj*Cπ)
  have hcRoom : 0 < cRoom := by dsimp only [cRoom]; positivity
  have hProjRoom : Cπ*cRoom = 1/(16*Bj) := by dsimp only [cRoom]; field_simp
  have hcRoomB : cRoom ≤ 1/(16*Bj) := by
    have hh := mul_le_mul_of_nonneg_right hCπ1 hcRoom.le
    simpa only [one_mul,hProjRoom] using hh
  have hcRoom1 : cRoom ≤ 1 := by
    apply hcRoomB.trans
    exact (div_le_one (by positivity : 0 < 16*Bj)).mpr (by linarith)
  let r0 : ℝ := min rgeom 1
  refine ⟨r0,Cgeo,Dlocal,cRoom,lt_min hrgeom zero_lt_one,min_le_right _ _,
    hCgeo,hDlocal,hDlocal1,hcRoom,hcRoom1,?_⟩
  intro hΩb hEi f0 hf0 U G hG htrace ξ η hξ hξcore hηcore W hW H
    amp hamp z R hR hRR0 hBall4 hLocal y hy ht
  let P := joinTangentialNormal (z,0)
  let t : ℝ := y (Fin.last m)
  let ρ : ℝ := R/(4*Bj)
  let r : ℝ := t/(4*Cgeo)
  have htpos : 0 < t := ht
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hCgp : 0 < Cgeo := zero_lt_one.trans_le hCgeo
  have hr : 0 < r := by dsimp only [r]; positivity
  have hSmall4 : ball P (cRoom*R) ⊆ ball P (4*R) := ball_subset_ball (by nlinarith)
  have hyK : y ∈ K := hBall4 (hSmall4 hy)
  have hyTarget := hKt hyK
  have hyPhys : (A.chart a).symm y ∈ Kphys := mem_image_of_mem _ hyK
  have hPflatP : Pflat P = P := by rw [hFlat P]; simp only [P,split_joinTangentialNormal]
  have hTan : dist (splitTangentialNormal y).1 z < ρ/2 := by
    calc
      _ = dist (Pflat y) (Pflat P) := by
        rw [hFlat y,hPflatP]
        exact (dist_join_tangential_zero _ _).symm
      _ ≤ ‖Pflat‖*dist y P := by
        change ‖Pflat y-Pflat P‖ ≤ ‖Pflat‖*‖y-P‖
        rw [←map_sub]
        exact Pflat.le_opNorm _
      _ ≤ Cπ*dist y P := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
      _ < Cπ*(cRoom*R) := mul_lt_mul_of_pos_left (mem_ball.mp hy) hCπ
      _ = ρ/4 := by dsimp only [ρ]; rw [←mul_assoc,hProjRoom]; ring
      _ < ρ/2 := by linarith
  have hPnormal : P (Fin.last m) = 0 := by simp only [P,joinTangentialNormal_last]
  have hLast : t ≤ dist y P := by
    have hh := PiLp.norm_apply_le (y-P) (Fin.last m)
    have he : |t| ≤ dist y P := by
      simpa only [t,Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
    exact (le_abs_self t).trans he
  have htρ : t ≤ ρ/2 := by
    calc
      t ≤ dist y P := hLast
      _ ≤ cRoom*R := (mem_ball.mp hy).le
      _ ≤ (1/(16*Bj))*R := mul_le_mul_of_nonneg_right hcRoomB hR.le
      _ = ρ/4 := by dsimp only [ρ]; ring
      _ ≤ ρ/2 := by linarith
  have htR : t ≤ R := hLast.trans ((mem_ball.mp hy).le.trans
    (mul_le_of_le_one_left hR.le hcRoom1))
  have hrRoom : r ≤ rgeom := by
    apply (div_le_self htpos.le (by linarith : 1 ≤ 4*Cgeo)).trans
    exact htR.trans (hRR0.trans (min_le_left _ _))
  obtain ⟨hClosed,hCoords⟩ := hGeometry ((A.chart a).symm y) hyPhys t ρ z
    (by dsimp only [t]; rw [(A.chart a).right_inv hyTarget]) htpos hrRoom htρ
    (by simpa only [(A.chart a).right_inv hyTarget] using hTan)
  have hBallNative : ∀ x ∈ closedBall ((A.chart a).symm y) r,
      (A.chart a) x ∈ ball P R := by
    intro x hx
    have hh := hCoords x hx
    have hAbs : |(A.chart a) x (Fin.last m)| ≤ R/(4*Bj) := by
      rw [abs_of_pos hh.2.2.2.1]
      exact hh.2.2.2.2
    have hg := hCylinder z (splitTangentialNormal ((A.chart a) x)).1 R
      ((A.chart a) x (Fin.last m)) hR hh.1 hAbs
    have heq : joinTangentialNormal ((splitTangentialNormal ((A.chart a) x)).1,
        (A.chart a) x (Fin.last m)) = (A.chart a) x := by
      change joinTangentialNormal (splitTangentialNormal ((A.chart a) x)) = (A.chart a) x
      exact join_splitTangentialNormal _
    simp only [joinCoordinate_last_eq_tangential_normal] at hg
    rw [heq] at hg
    exact hg
  have hBallR : ball P R ⊆ K :=
    (ball_subset_ball (by linarith : R ≤ 4*R)).trans hBall4
  have hLocalR (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp :=
    (hLocal i).mono (fun x hx he => hx (ball_subset_ball (by linarith : R ≤ 4*R) he))
  have hPhysCap := hCap hΩb hEi f0 hf0 U G hG htrace ξ η hξ hξcore hηcore W hW
    (ball P R) hBallR amp hamp hLocalR
  have hBallΩ : ball ((A.chart a).symm y) r ⊆ Ω :=
    ball_subset_closedBall.trans (hClosed.trans inter_subset_left)
  refine ⟨hClosed.trans inter_subset_left,?_⟩
  filter_upwards [hPhysCap.filter_mono (ae_mono (domainMeasure_le hBallΩ)),
    ae_restrict_mem isOpen_ball.measurableSet] with x hx hxBall
  have hxClosed := ball_subset_closedBall hxBall
  exact hx (hClosed hxClosed).2 (hBallNative x hxClosed)

end WeightedCalderon.CriticalRegularity
