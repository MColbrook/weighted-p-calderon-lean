module
public import SourceJointAnnulusFullNormalSystem
public import SourceNoncriticalBoundaryFullGradientPower
public import NativeClassicalGradientRanges
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! ORIGINAL gamma and the true capped weak PDE construct ONE actual interior
C1 representative and the universal forcing/drop/FULL-gradient-power alternative.
Both actual/reference annuli and the true ALL-H1 normal system are constructed,
then discharged through the attained branch. The output alternatives concern the
SAME actual classical chart gradient, ready for literal finite stopping iteration.
All scalar/gradient representatives and weak identities are genuine.
No C1, Holder, value, active-band or normal/tangent power certificate is supplied.
Boundary-centre orthogonality and source core geometry remain explicit.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_universal_boundary_gradient_power_alternative
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => A0.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (γ f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O) (hclO : closure Ω⊆O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x∈O,0<γ x)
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
    : ∃ b : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x ∈ Ω, Real.exp (b x) = γ x) ∧
    let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
    ∃ (Bamp kdrop cPower Cpower Cscale R0 : ℝ) (aPower : ℝ≥0),
      0 < Bamp ∧ 0 < kdrop ∧ kdrop < 1 ∧ 0 < cPower ∧ cPower ≤ 1 ∧
      0 < Cpower ∧ 0 < Cscale ∧ 0 < R0 ∧ R0 ≤ 1/4 ∧
      0 < aPower ∧ aPower < 1 ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p γ ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U w x ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Gc : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
        lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1≤2) W =
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff aChart) (A0.chart_symm_contDiff aChart)
            (A0.chart_target_bounded aChart) (A0.chart_mem_iff_upper aChart)
            ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        ContDiffOn ℝ 1 v Ω ∧ ContinuousOn Gc Ω ∧
        v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[domainMeasure (m+1) Ω] wkpGradientCLM U ∧
        (∀ x ∈ Ω, HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        let vc := fun y => v ((A0.chart aChart).symm y)
        ContDiffOn ℝ 1 vc (interior Kdatum ∩ HalfSpace.upper (m+1)) ∧
        (∀ i, ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ interior Kdatum → |gradient vc y i| ≤ Bamp) ∧
        ∀ amp : ℝ,0<amp → amp≤Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
        0<R → R≤R0 →
        ball (joinTangentialNormal (z,0)) (4*R)⊆Kdatum →
        (∀ y∈ball (joinTangentialNormal (z,0)) (4*R),χ y=1) →
        (∀ i : Fin (m+1),i≠Fin.last m →
          ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y∈ball (joinTangentialNormal (z,0)) (4*R) →
          |gradient vc y i|≤amp) →
        (amp ≤ Cscale*R) ∨
        (∀ i, ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ ball (joinTangentialNormal (z,0)) (R/2) →
          |gradient vc y i| ≤ kdrop*amp) ∨
        ∀ r : ℝ, 0 < r → r ≤ cPower*R →
          ∃ d : EuclideanSpace ℝ (Fin (m+1)),
            ∀ᵐ y ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict
              (ball (joinTangentialNormal (z,0)) r),
              ‖gradient vc y-d‖ ≤ Cpower*amp*(r/R)^(aPower : ℝ) := by
  classical
  obtain ⟨b,hb,hbc,hWeight,hRest⟩ :=
    exists_original_weight_source_joint_annulus_full_normal_system
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 γ f0 O hO hclO hγ hγpos
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨b,hb,hbc,hWeight,?_⟩
  let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
  obtain ⟨Bamp,Dscale,θBand,kdrop,cAlt,CscaleAlt,rAlt,H0,hBamp,hDscale,hθBand,hθBand1,
    hkdrop,hkdrop1,hcAlt,hcAltQuarter,hCscaleAlt,hrAlt,hrAltQuarter,hH0,hHess,hSource⟩ := hRest
  obtain ⟨Pflat,ν,aPower,Cfull,CscaleFull,rFull,cSmall,hFlat,hν,haPower,haPower1,hCfull,
    hCscaleFull,hrFull,hrFull1,hcSmall,hcSmall1,hFull⟩ :=
    exists_actual_capped_source_noncritical_boundary_full_gradient_power A0 hΩb hΩne aChart
      (hE.of_le (by simp)) hEi Kdatum hKdatum hKt f0 hf0 η hηcore p hp b hb hbc
      Ncap E0 hNcap hE0 θBand (Dscale*Bamp) hθBand hθBand1 hq2 hq
  let cPower : ℝ := cSmall*cAlt
  have hcAlt1 : cAlt ≤ 1 := hcAltQuarter.trans (by norm_num)
  have hcPower : 0 < cPower := mul_pos hcSmall hcAlt
  have hcPower1 : cPower ≤ 1 := (mul_le_mul hcSmall1 hcAlt1 hcAlt.le (by norm_num)).trans_eq (by ring)
  let Cpower : ℝ := Cfull/cAlt^(aPower : ℝ)
  have hCpower : 0 < Cpower := by dsimp only [Cpower]; positivity
  let Cscale : ℝ := max CscaleAlt (CscaleFull*cAlt)
  have hCscale : 0 < Cscale := hCscaleAlt.trans_le (le_max_left _ _)
  let R0 : ℝ := min rAlt rFull
  refine ⟨Bamp,kdrop,cPower,Cpower,Cscale,R0,aPower,hBamp,hkdrop,hkdrop1,hcPower,
    hcPower1,hCpower,hCscale,lt_min hrAlt hrFull,(min_le_left _ _).trans hrAltQuarter,
    haPower,haPower1,?_⟩
  intro ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hWeightAE : ∀ᵐ x ∂domainMeasure (m+1) Ω, Real.exp (b x) = γ x := by
    filter_upwards [ae_restrict_mem A0.isOpen.measurableSet] with x hx
    exact hWeight x hx
  have hWeakB : ∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
        (domainMeasure (m+1) Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
        ∂domainMeasure (m+1) Ω) = 0 := by
    intro w
    have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w
        =ᵐ[domainMeasure (m+1) Ω] nativeCappedFluxPair p γ ε L U w := by
      filter_upwards [hWeightAE] with x hx
      simp only [nativeCappedFluxPair,hx]
    exact ⟨(hWeak w).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hWeak w).2⟩
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,hPower⟩ := hFull ε L hε hε1 hL U hWeakB hEnergy hGlobal
  obtain ⟨W,J,CJ,Q,S,A,B,GQ,GS,hW0,hW,hRange,hSys,hZero,hAlt⟩ :=
    hSource ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  let Core := interior Kdatum ∩ HalfSpace.upper (m+1)
  have hCore : IsOpen Core := isOpen_interior.inter (HalfSpace.isOpen_upper (m+1))
  have hCoreK : Core ⊆ Kdatum := inter_subset_left.trans interior_subset
  obtain ⟨hvc,hvcAE,hvcGrad,hvcFirst⟩ :=
    actual_native_chart_C1_representative_and_first_fields_on_core A0 aChart hEi f0 hf0 U G hG
      htrace ξ η hξtarget Kdatum hKt (fun y hy => (hξcore y hy).self_of_nhds)
      (fun y hy => (hηcore y hy).self_of_nhds) W hW v hv hva Core hCore
      inter_subset_right hCoreK
  have hFirst := actual_native_C1_first_fields_ae_on_open_upper_core (W+H) vc Core hCore
    inter_subset_right hvc hvcAE
  have hGradFirst (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y ∈ Core →
      gradient vc y i = wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y := by
    filter_upwards [hFirst i] with y hy he
    exact (PDE.gradient_apply_eq_partialDeriv vc y i).trans (hy he)
  have hNativeCoord (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y =
        wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y i := by
    rw [native_first_field_base_eq_lower_coordinate]
    filter_upwards [wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) (W+H))]
      with y hy
    exact (hy i).symm
  have hCoreCap (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ interior Kdatum → |gradient vc y i| ≤ Bamp := by
    filter_upwards [hGradFirst i,hNativeCoord i,hRange,
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with y hy hn hr hyU hyK
    rw [hy ⟨hyK,hyU⟩,hn]
    have hnrm : |wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y i| ≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y) i
    exact hnrm.trans (hr (interior_subset hyK))
  refine ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,?_⟩
  intro amp hamp hampB z R hR hRR0 hBall4 hχ hOrth hCap
  let P := joinTangentialNormal (z,0)
  have hBallInterior : ball P (4*R) ⊆ interior Kdatum := isOpen_ball.subset_interior_iff.mpr hBall4
  have hNativeCap (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ ball P (4*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y| ≤ amp := by
    filter_upwards [hGradFirst i,hCap i,
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with y hi hc hyU hy
    rw [←hi ⟨hBallInterior hy,hyU⟩]
    exact hc hy
  by_cases hForce : amp ≤ Cscale*R
  · exact Or.inl hForce
  have hNotForce : Cscale*R < amp := lt_of_not_ge hForce
  rcases hAlt amp hamp hampB z R hR (hRR0.trans (min_le_left _ _))
    hBall4 hχ hOrth hNativeCap with hOldForce | hDrop | hBand
  · exact False.elim (hForce ((hOldForce.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le))))
  · right; left
    intro i
    filter_upwards [hDrop i,hGradFirst i,
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with y hd hi hyU hy
    have hy4 : y ∈ ball P (4*R) := ball_subset_ball (by linarith : R/2 ≤ 4*R) hy
    rw [hi ⟨hBallInterior hy4,hyU⟩]
    exact hd hy
  · right; right
    intro r hr hrPower
    let Rgood : ℝ := cAlt*R
    have hRgood : 0 < Rgood := mul_pos hcAlt hR
    have hRgoodR : Rgood ≤ R := mul_le_of_le_one_left hR.le hcAlt1
    have hRgoodFull : Rgood ≤ rFull := hRgoodR.trans (hRR0.trans (min_le_right _ _))
    have hSmall4 : ball P (4*Rgood) ⊆ ball P (4*R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_left hRgoodR (by norm_num))
    have hχGood : ∀ x ∈ ball P Rgood,χ x = 1 :=
      fun x hx => hχ x (ball_subset_ball (by linarith : Rgood ≤ 4*R) hx)
    have hScaleGood : CscaleFull*Rgood ≤ amp := by
      have hh := mul_le_mul_of_nonneg_right (le_max_right CscaleAlt (CscaleFull*cAlt)) hR.le
      have hsc : CscaleFull*Rgood ≤ Cscale*R := by
        simpa only [Rgood,mul_assoc] using hh
      exact hsc.trans hNotForce.le
    have hCapGood (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∈ ball P (4*Rgood) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y| ≤ amp :=
      (hNativeCap i).mono (fun y hy he => hy (hSmall4 he))
    have hμ : 0 < Dscale*amp := mul_pos (zero_lt_one.trans_le hDscale) hamp
    have hμN : Dscale*amp ≤ Dscale*Bamp := mul_le_mul_of_nonneg_left hampB (by linarith)
    have hP : P ∈ HalfSpace.boundary (m+1) := by
      change P (Fin.last m) = 0
      simp only [P,joinTangentialNormal_last]
    obtain ⟨d,hd⟩ := hPower G hG htrace ξ θcut χ hξtarget hξcore W hW0 hW
      J CJ Q S A B GQ GS hSys hZero amp (Dscale*amp) hamp hμ hμN P Rgood hP hRgood
      hRgoodFull (hSmall4.trans hBall4) hχGood hScaleGood hBand hCapGood r hr
      (by simpa only [cPower,Rgood,mul_assoc] using hrPower)
    let φ := (fderiv ℝ (fun y => η y*f0 ((A0.chart aChart).symm y)) P).comp Pflat+d • ν
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m+1)))).symm φ,?_⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      (ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet).filter_mono
        (ae_mono Measure.restrict_le_self)] with y hyBall hyUpper
    rw [norm_gradient_sub_riesz_eq_fderiv_sub]
    have hErr := hd y ⟨hyBall,hyUpper⟩
    have heq : Cfull*amp*(r/Rgood)^(aPower : ℝ) =
        Cpower*amp*(r/R)^(aPower : ℝ) := by
      have hh : r/Rgood = (r/R)/cAlt := by dsimp only [Rgood]; field_simp <;> ring
      rw [hh,Real.div_rpow (div_nonneg hr.le hR.le) hcAlt.le]
      dsimp only [Cpower]
      ring
    exact hErr.trans_eq heq

end WeightedCalderon.CriticalRegularity
