module
public import FirstLogSourceLargeDatumFinitePhysicalGradientCollar
public import FirstLogSourceSmallDatumAllComponentAlternative
import Mathlib.Tactic

/-! First-log uniform family: constants before EVERY coefficient, only physical-domain J0/J1. Attributed source proof retained. EVERY tangent datum: actual physical UNKNOWN-gradient collar
OR strict contraction of EVERY native gradient component, OR forcing scale.
The source small-datum constructor and genuine finite large-datum physical
collar are joined on the SAME actual H2 graph by true lower-order injectivity.
Both starting budgets give the returned real maximum-component cap. No
small/large-datum, small-normal, H2, reference positivity, unknown-gradient
collar, C1/Holder or altered PDE certificate is an input.
Every p>1, including p=n and both regimes, is retained.
Codex AI; accepted source small-datum proof and
genuine finite physical collar are reused with explicit attribution. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_universal_physical_gradient_or_component_drop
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
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆(A0.chart aChart).source) :
    let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
    ∃ Bamp κ kdrop c Cscale r0 : ℝ,
      0<Bamp ∧ 0<κ ∧ κ<kdrop ∧ kdrop<1 ∧ 0<c ∧ c≤1 ∧
      0<Cscale ∧ 0<r0 ∧ r0≤1/4 ∧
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
        0<R → R≤r0 →
        ball (joinTangentialNormal (z,0)) (4*R)⊆Kdatum →
        (∀ y∈ball (joinTangentialNormal (z,0)) (4*R),χ y=1) →
        (∀ i : Fin (m+1),i≠Fin.last m →
          ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp) →
        (amp≤Cscale*R) ∨
        (∀ᵐ x ∂domainMeasure (m+1) Ω,x∈Kphys →
          dist (splitTangentialNormal ((A0.chart aChart) x)).1 z<c*R →
          0<(A0.chart aChart) x (Fin.last m) →
          (A0.chart aChart) x (Fin.last m)≤c*R →
          κ*amp≤‖wkpGradientCLM U x‖) ∨
        (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) (R/2) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤kdrop*amp) := by
  intro H
  obtain ⟨Bsmall,κsmall,kdrop,δtan,Csmall,rsmall,hBsmall,hκsmall,hκdrop,hkdrop,
      hδtan,hCsmall,hrsmall,hSmallSource⟩ :=
    exists_first_log_uniform_weighted_source_small_datum_all_component_alternative
      hq2 hqtop hq A0 hΩb aChart hE hEi p hp f0 hf0 J0 J1 hJ1
      Ncap hNcap ξ η χ θcut hξtarget hξbound Kdatum V hKdatum hKt hV hKV
      hχK hξcore hηcore hθcore
  have hkdropPos : 0<kdrop := hκsmall.trans hκdrop
  obtain ⟨Blarge,κlarge,clarge,Clarge,rlarge,hBlarge,hκlarge,hκlarge1,
      hclarge,hclarge1,hClarge,hrlarge,hrlargeQuarter,hLargeSource⟩ :=
    exists_first_log_uniform_source_large_datum_finite_physical_gradient_collar
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1 hf0
      Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
      Kphys hKphys hKsource δtan hδtan
  obtain ⟨Bframe,hBframe,hNormalPhysical⟩ :=
    exists_actual_source_physical_gradient_floor_of_native_component_floor
      A0 aChart Kdatum hKdatum hKt
  obtain ⟨Bg,hBg,hCylinderBall⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  have hBgp : 0<Bg := lt_of_lt_of_le zero_lt_one hBg
  let Bamp : ℝ := min Blarge Bsmall
  have hBamp : 0<Bamp := lt_min hBlarge hBsmall
  let κ : ℝ := min (min κlarge (κsmall/Bframe)) (kdrop/2)
  have hκ : 0<κ := lt_min (lt_min hκlarge (div_pos hκsmall hBframe)) (half_pos hkdropPos)
  have hκdrop' : κ<kdrop := (min_le_right _ _).trans_lt (by linarith)
  have hκLarge : κ≤κlarge := (min_le_left _ _).trans (min_le_left _ _)
  have hκSmall : κ≤κsmall/Bframe := (min_le_left _ _).trans (min_le_right _ _)
  let c : ℝ := min clarge (1/(8*Bg))
  have hc : 0<c := lt_min hclarge (by positivity)
  have hc1 : c≤1 := (min_le_left _ _).trans hclarge1
  have hcLarge : c≤clarge := min_le_left _ _
  have hcSmall : c≤1/(8*Bg) := min_le_right _ _
  let Cscale : ℝ := max Clarge Csmall
  have hCscale : 0<Cscale := hClarge.trans_le (le_max_left _ _)
  let r0 : ℝ := min rlarge rsmall
  have hr0 : 0<r0 := lt_min hrlarge hrsmall
  have hr0Quarter : r0≤1/4 := (min_le_left _ _).trans hrlargeQuarter
  refine ⟨Bamp,κ,kdrop,c,Cscale,r0,hBamp,hκ,hκdrop',hkdrop,hc,hc1,hCscale,hr0,hr0Quarter,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,hW0,hW,hRangeSmall,hSmall⟩ :=
    hSmallSource b hb hbc hb0 hb1 ε L hε hL U G hG htrace hWeak hGlobal
  obtain ⟨Wlarge,hWlarge0,hWlarge,hRangeLarge,hLarge⟩ :=
    hLargeSource b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hWsame : Wlarge=W := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    exact hWlarge.trans hW.symm
  rw [hWsame] at hRangeLarge hLarge
  have hRange : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈Kdatum →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp := by
    filter_upwards [hRangeLarge,hRangeSmall] with y hl hs hy
    exact le_min (hl hy) (hs hy)
  refine ⟨W,hW0,hW,hRange,?_⟩
  intro amp hamp hampB z R hR hRr0 hBall4 hχBall hOrth hLocal
  have hampLarge : amp≤Blarge := hampB.trans (min_le_left _ _)
  have hampSmall : amp≤Bsmall := hampB.trans (min_le_right _ _)
  have hRlarge : R≤rlarge := hRr0.trans (min_le_left _ _)
  have hRsmall : R≤rsmall := hRr0.trans (min_le_right _ _)
  by_cases hScale : amp≤Cscale*R
  · exact Or.inl hScale
  right
  let f := fun y => η y*f0 ((A0.chart aChart).symm y)
  let P := joinTangentialNormal (z,0)
  by_cases hSmallDatum : ‖smoothTangentDatumField f (Fin.last m) P‖≤δtan*amp
  · have hBall2 : ball P (2*R)⊆ball P (4*R) := ball_subset_ball (by linarith)
    have hLocal2 : ∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp :=
      fun i => (hLocal i).mono (fun _ hy hx => hy (hBall2 hx))
    have hRScaleSmall : R≤amp/Csmall := (le_div_iff₀ hCsmall).mpr (by
      have hh := (mul_le_mul_of_nonneg_right (le_max_right Clarge Csmall) hR.le).trans
        (lt_of_not_ge hScale).le
      nlinarith only [hh])
    rcases hSmall amp hamp hampSmall z R hR hRsmall hRScaleSmall
        (hBall2.trans hBall4) (fun y hy => hχBall y (hBall2 hy)) hOrth hSmallDatum hLocal2 with
        hNormal | hDrop
    · left
      have hFace4 : ball P (R/2)⊆ball P (4*R) := ball_subset_ball (by linarith)
      have hPhysical := hNormalPhysical hΩb hEi f0 hf0 U G hG htrace ξ η hξtarget
        hξcore hηcore W hW (ball P (R/2)) (hFace4.trans hBall4)
        (Fin.last m) (κsmall*amp) hNormal
      have hWidth : c*R≤(R/2)/(4*Bg) := by
        calc
          _ ≤ (1/(8*Bg))*R := mul_le_mul_of_nonneg_right hcSmall hR.le
          _ = _ := by ring
      filter_upwards [hPhysical] with x hx hxK hxTan hxPos hxHeight
      have hNormalHeight : |(A0.chart aChart) x (Fin.last m)|≤(R/2)/(4*Bg) := by
        rw [abs_of_pos hxPos]
        exact hxHeight.trans hWidth
      have hInside := hCylinderBall z (splitTangentialNormal ((A0.chart aChart) x)).1
        (R/2) ((A0.chart aChart) x (Fin.last m)) (half_pos hR)
        (hxTan.trans_le hWidth) hNormalHeight
      have hJoin : joinCoordinate (Fin.last m)
          ((splitTangentialNormal ((A0.chart aChart) x)).1,(A0.chart aChart) x (Fin.last m))=
          (A0.chart aChart) x := by
        rw [joinCoordinate_last_eq_tangential_normal]
        exact join_splitTangentialNormal ((A0.chart aChart) x)
      have hChartBall : (A0.chart aChart) x∈ball P (R/2) := by
        simpa only [hJoin,joinCoordinate_last_eq_tangential_normal,Metric.mem_ball,P] using hInside
      have hh := hx (hKsource hxK) hChartBall
      calc
        κ*amp ≤ (κsmall/Bframe)*amp := mul_le_mul_of_nonneg_right hκSmall hamp.le
        _ = (κsmall*amp)/Bframe := by ring
        _ ≤ ‖wkpGradientCLM U x‖ := hh
    · exact Or.inr hDrop
  · left
    have hLargeDatum : δtan*amp≤‖smoothTangentDatumField f (Fin.last m) P‖ :=
      (lt_of_not_ge hSmallDatum).le
    have hScaleLarge : Clarge*R≤amp :=
      (mul_le_mul_of_nonneg_right (le_max_left Clarge Csmall) hR.le).trans
        (lt_of_not_ge hScale).le
    have hPhysical := hLarge amp hamp hampLarge z R hR hRlarge hScaleLarge
      hBall4 hχBall hOrth hLocal hLargeDatum
    filter_upwards [hPhysical] with x hx hxK hxTan hxPos hxHeight
    have hWidth : c*R≤clarge*R := mul_le_mul_of_nonneg_right hcLarge hR.le
    have hh := hx hxK (hxTan.trans_le hWidth) hxPos (hxHeight.trans hWidth)
    exact (mul_le_mul_of_nonneg_right hκLarge hamp.le).trans hh

end WeightedCalderon.CriticalRegularity
