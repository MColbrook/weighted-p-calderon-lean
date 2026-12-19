module
public import FirstLogSourceLargeDatumPhysicalAEGradientCollar
public import SourcePhysicalNormalGradientFloor
public import FirstLogSourceFiniteAbsoluteNormalAlternative
import Mathlib.Tactic

/-! First-log uniform family (Codex AI), with constants before EVERY coefficient and only physical-domain J0/J1. Attributed source proof. genuine large-datum UNKNOWN physical collar after FINITE
normal iteration. The source constructor builds the SAME actual H2 W. Both real
finite alternatives are discharged: a large absolute normal gives a physical
floor through the actual inverse frame; a small normal gives the actual
PDE/affine physical floor. No small-normal, native H2, lower-collar, value,
physical-cap, representative or C1/Holder certificate is an input.
Every p>1 is retained, including p=n and both regimes.
Codex AI; attributed actual finite-source, physical
frame, Sobolev vertical and Root PDE interpolation proofs are reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_large_datum_finite_physical_gradient_collar
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => A0.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (hf0 : ContDiff ℝ ∞ f0)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q) (hqtop : q≠⊤)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θpde<k0) (hkk : k0<k1) (hk1 : k1<1)
    (ξ η χ θcut : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun⊆(A0.chart aChart).target)
    (hξbound : ∀ y∈HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (Kdatum V : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKdatum : IsCompact Kdatum) (hKt : Kdatum⊆(A0.chart aChart).target)
    (hV : IsOpen V) (hKV : Kdatum⊆V) (hχK : tsupport χ.toFun⊆Kdatum)
    (hξcore : ∀ y∈Kdatum,ξ.toFun=ᶠ[nhds y] 1)
    (hηcore : ∀ y∈Kdatum,η.toFun=ᶠ[nhds y] 1)
    (hθcore : EqOn θcut.toFun (fun _ => 1) V)
    (Kphys : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆(A0.chart aChart).source)
    (aDatum : ℝ) (haDatum : 0<aDatum) :
    let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
    ∃ Bamp κ c Cscale r0 : ℝ,
      0<Bamp ∧ 0<κ ∧ κ<1 ∧ 0<c ∧ c≤1 ∧ 0<Cscale ∧ 0<r0 ∧ r0≤1/4 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1≤2) W=
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff aChart) (A0.chart_symm_contDiff aChart)
            (A0.chart_target_bounded aChart) (A0.chart_mem_iff_upper aChart)
            ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈Kdatum →
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp) ∧
        ∀ amp : ℝ,0<amp → amp≤Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
        0<R → R≤r0 → Cscale*R≤amp →
        ball (joinTangentialNormal (z,0)) (4*R)⊆Kdatum →
        (∀ y∈ball (joinTangentialNormal (z,0)) (4*R),χ y=1) →
        (∀ i : Fin (m+1),i≠Fin.last m →
          ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp) →
        aDatum*amp≤‖smoothTangentDatumField
          (fun y => η y*f0 ((A0.chart aChart).symm y)) (Fin.last m)
          (joinTangentialNormal (z,0))‖ →
        ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈Kphys →
          dist (splitTangentialNormal ((A0.chart aChart) x)).1 z<c*R →
          0<(A0.chart aChart) x (Fin.last m) →
          (A0.chart aChart) x (Fin.last m)≤c*R →
          κ*amp≤‖wkpGradientCLM U x‖ := by
  intro H
  obtain ⟨δ,κsmall,Csmall,Rsmall,Cgeo,Bsmall,
      hδ,hδ1,hκsmall,hCsmall,hRsmall,hRsmall1,hCgeo,hBsmall,hSmallSource⟩ :=
    exists_first_log_uniform_source_large_datum_normal_small_physical_AE_gradient_collar
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 J0 J1 hJ1
      Ncap hNcap E0 hE0 hq2 hq hθk hkk hk1 f0 hf0 Kphys Kdatum
      hKphys hKsource hKdatum hKt aDatum haDatum
  obtain ⟨D0,H0,Bamp,κnormal,cnormal,Cfinite,hD0,hH0,hBamp,hκnormal,hcnormal,hcnormal1,
      hCfinite,hHcap,hHess,hFiniteSource⟩ :=
    exists_first_log_uniform_weighted_source_finite_absolute_normal_alternative
      hq2 hqtop hq A0 hΩb aChart hE hEi p hp f0 hf0 J0 J1 hJ1
      Ncap δ hNcap hδ hδ1 ξ η χ θcut hξtarget hξbound Kdatum V hKdatum hKt hV hKV
      hχK hξcore hηcore hθcore
  obtain ⟨Bframe,hBframe,hNormalPhysical⟩ :=
    exists_actual_source_physical_gradient_floor_of_native_component_floor
      A0 aChart Kdatum hKdatum hKt
  obtain ⟨Bg,hBg,hCylinderBall⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  let B : ℝ := max Bsmall Bg
  have hB : 1≤B := hBsmall.trans (le_max_left _ _)
  have hBp : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hBsmallp : 0<Bsmall := lt_of_lt_of_le zero_lt_one hBsmall
  have hBgp : 0<Bg := lt_of_lt_of_le zero_lt_one hBg
  let c : ℝ := cnormal/(8*B)
  have hc : 0<c := by dsimp [c];positivity
  have hcN : c≤cnormal := div_le_self hcnormal.le (by linarith)
  have hc1 : c≤1 := hcN.trans hcnormal1
  let κ : ℝ := min (min (κnormal/Bframe) κsmall) (1/2)
  have hκ : 0<κ := lt_min (lt_min (div_pos hκnormal hBframe) hκsmall) (by norm_num)
  have hκ1 : κ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hκN : κ≤κnormal/Bframe := (min_le_left _ _).trans (min_le_left _ _)
  have hκSmall : κ≤κsmall := (min_le_left _ _).trans (min_le_right _ _)
  let Cscale : ℝ := max Cfinite Csmall
  have hCscale : 0<Cscale := hCfinite.trans_le (le_max_left _ _)
  let r0 : ℝ := min (1/4) Rsmall
  have hr0 : 0<r0 := lt_min (by norm_num) hRsmall
  have hr0quarter : r0≤1/4 := min_le_left _ _
  refine ⟨Bamp,κ,c,Cscale,r0,hBamp,hκ,hκ1,hc,hc1,hCscale,hr0,hr0quarter,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,J,Cjoint,Q,S,Arow,Brow,GQ,GS,hW0,hW,hSystem,hOwn,hRange,hFinite⟩ :=
    hFiniteSource b hb hbc hb0 hb1 ε L hε hL U G hG htrace hWeak hGlobal
  refine ⟨W,hW0,hW,hRange,?_⟩
  intro amp hamp hampB z R hR hRr0 hScale hBall4 hχBall hOrth hLocal hLarge
  have hRquarter : R≤1/4 := hRr0.trans hr0quarter
  have hRsmall : R≤Rsmall := hRr0.trans (min_le_right _ _)
  have hScaleFinite : Cfinite*R≤amp :=
    (mul_le_mul_of_nonneg_right (le_max_left Cfinite Csmall) hR.le).trans hScale
  have hScaleSmall : Csmall*R≤amp :=
    (mul_le_mul_of_nonneg_right (le_max_right Cfinite Csmall) hR.le).trans hScale
  have hRFinite : R≤amp/Cfinite := (le_div_iff₀ hCfinite).mpr (by nlinarith only [hScaleFinite])
  let rface : ℝ := cnormal*R
  have hrface : 0<rface := mul_pos hcnormal hR
  have hrfaceR : rface≤R := mul_le_of_le_one_left hR.le hcnormal1
  have hrface1 : rface≤1 := hrfaceR.trans (by linarith)
  have hFace4 : ball (joinTangentialNormal (z,0)) rface⊆
      ball (joinTangentialNormal (z,0)) (4*R) :=
    ball_subset_ball (hrfaceR.trans (by linarith))
  have hBallFace : ball (joinTangentialNormal (z,0)) rface⊆Kdatum := hFace4.trans hBall4
  have hLocalFace : ∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y∈ball (joinTangentialNormal (z,0)) rface →
      |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp :=
    fun i => (hLocal i).mono (fun _ hy hx => hy (hFace4 hx))
  have hScaleFace : Csmall*rface≤amp :=
    (mul_le_mul_of_nonneg_left hrfaceR hCsmall.le).trans hScaleSmall
  have hWidthSmall : c*R≤(rface/(4*Bsmall))/2 := by
    calc
      c*R = rface/(8*B) := by dsimp [c,rface];ring
      _ ≤ rface/(8*Bsmall) := div_le_div_of_nonneg_left hrface.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left Bsmall Bg) (by norm_num))
      _ = (rface/(4*Bsmall))/2 := by ring
  have hWidthGeom : c*R≤rface/(4*Bg) := by
    calc
      c*R = rface/(8*B) := by dsimp [c,rface];ring
      _ ≤ rface/(4*Bg) := div_le_div_of_nonneg_left hrface.le (by positivity) (by
        have hh : Bg≤B := le_max_right _ _
        nlinarith)
  have hChartInside (x : EuclideanSpace ℝ (Fin (m+1)))
      (hxTan : dist (splitTangentialNormal ((A0.chart aChart) x)).1 z<c*R)
      (hxPos : 0<(A0.chart aChart) x (Fin.last m))
      (hxHeight : (A0.chart aChart) x (Fin.last m)≤c*R) :
      (A0.chart aChart) x∈ball (joinTangentialNormal (z,0)) rface := by
    have hNormal : |(A0.chart aChart) x (Fin.last m)|≤rface/(4*Bg) := by
      rw [abs_of_pos hxPos]
      exact hxHeight.trans hWidthGeom
    have hh := hCylinderBall z (splitTangentialNormal ((A0.chart aChart) x)).1
      rface ((A0.chart aChart) x (Fin.last m)) hrface
      (hxTan.trans_le hWidthGeom) hNormal
    have hJoin : joinCoordinate (Fin.last m)
        ((splitTangentialNormal ((A0.chart aChart) x)).1,(A0.chart aChart) x (Fin.last m))=
        (A0.chart aChart) x := by
      rw [joinCoordinate_last_eq_tangential_normal]
      exact join_splitTangentialNormal ((A0.chart aChart) x)
    simpa only [hJoin,joinCoordinate_last_eq_tangential_normal,Metric.mem_ball] using hh
  rcases hFinite amp hamp hampB z R hR hRquarter hRFinite hBall4 hχBall hOrth hLocal with
      hNormal | hSmall
  · have hPhysical := hNormalPhysical hΩb hEi f0 hf0 U G hG htrace ξ η hξtarget
      hξcore hηcore W hW (ball (joinTangentialNormal (z,0)) rface) hBallFace
      (Fin.last m) (κnormal*amp) hNormal
    filter_upwards [hPhysical] with x hx hxK hxTan hxPos hxHeight
    have hh := hx (hKsource hxK) (hChartInside x hxTan hxPos hxHeight)
    calc
      κ*amp ≤ (κnormal/Bframe)*amp := mul_le_mul_of_nonneg_right hκN hamp.le
      _ = (κnormal*amp)/Bframe := by ring
      _ ≤ ‖wkpGradientCLM U x‖ := hh
  · have hPhysical := hSmallSource b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
      ξ η hξtarget hξcore hηcore W hW0 hW z rface amp hrface hrface1 hamp
      hScaleFace hBallFace hSmall hLocalFace hLarge
    filter_upwards [hPhysical] with x hx hxK hxTan hxPos hxHeight
    have hCgeop : 0<Cgeo := lt_of_lt_of_le zero_lt_one hCgeo
    have hRadius : (A0.chart aChart) x (Fin.last m)/(4*Cgeo)≤Rsmall :=
      (div_le_self hxPos.le (by linarith)).trans
        (hxHeight.trans ((mul_le_of_le_one_left hR.le hc1).trans hRsmall))
    have hh := hx hxK hxPos hRadius (hxHeight.trans hWidthSmall) (hxTan.trans_le hWidthSmall)
    exact (mul_le_mul_of_nonneg_right hκSmall hamp.le).trans hh

end WeightedCalderon.CriticalRegularity
