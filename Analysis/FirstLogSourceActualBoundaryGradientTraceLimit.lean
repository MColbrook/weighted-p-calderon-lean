module
public import FirstLogSourceUniversalPointwiseBoundaryGradientPower
public import ActualUpperTraceLimit
public import FirstLogSourceUniversalBoundaryGradientPower
public import ContinuousOpenRangeConsequences
public import FirstLogSourceUniversalPointwiseBoundaryGradientPower
public import ActualUpperTraceLimit
public import FirstLogSourceUniversalBoundaryGradientPowerAlternative
public import ForcedDropVectorPowerRange
public import SourceJointAnnulusFullNormalSystem
public import SourceNoncriticalBoundaryFullGradientPower
public import NativeClassicalGradientRanges
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! First-log uniform family with constants before EVERY b and only physical-domain first jets, attributed original proof by Codex AI. The SAME scalar constructed from the original capped weak PDE has true
pointwise boundary gradient power AND its actual Dirichlet boundary limit.
The real native H2 zero trace, exact base representative, actual normal cap and
genuine Sobolev ACL construct the height value error. Actual continuity upgrades
it pointwise, then forces convergence to the prescribed smooth datum at the
boundary. No scalar trace value or boundary continuity certificate is supplied.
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

theorem exists_first_log_uniform_source_boundary_gradient_power_and_actual_trace_limit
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
    :
    let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
    ∃ (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
      (cValue Bamp cPower Cpower R0 : ℝ) (aPower : ℝ≥0),
      (∀ x,Pflat x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      0 < cValue ∧ cValue ≤ 1 ∧ 0 < Bamp ∧ 0 < cPower ∧ cPower ≤ 1 ∧ 0 < Cpower ∧
      0 < R0 ∧ R0 ≤ 1/4 ∧ 0 < aPower ∧ aPower < 1 ∧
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
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),
        0<R → R≤R0 →
        ball (joinTangentialNormal (z,0)) (4*R)⊆Kdatum →
        (∀ y∈ball (joinTangentialNormal (z,0)) (4*R),χ y=1) →
        (∀ i : Fin (m+1),i≠Fin.last m →
          ⟪chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart aChart) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        (∀ y ∈ ball (joinTangentialNormal (z,0)) (cValue*R) ∩ HalfSpace.upper (m+1),
          |vc y-η (Pflat y)*f0 ((A0.chart aChart).symm (Pflat y))| ≤
            Bamp*y (Fin.last m)) ∧
        Tendsto vc (nhdsWithin (joinTangentialNormal (z,0)) (HalfSpace.upper (m+1)))
          (nhds (f0 ((A0.chart aChart).symm (joinTangentialNormal (z,0))))) ∧
        ∀ r : ℝ, 0 < r → r ≤ cPower*R →
          ∃ d : EuclideanSpace ℝ (Fin (m+1)),
            (∀ y ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
              ‖gradient vc y-d‖ ≤ Cpower*Bamp*(r/R)^(aPower : ℝ)) ∧
            ∀ x ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
              ∀ y ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
                ‖gradient vc x-gradient vc y‖ ≤ 2*Cpower*Bamp*(r/R)^(aPower : ℝ) := by
  classical
  intro H
  obtain ⟨Bamp,cPower,Cpower,R0,aPower,hBamp,hcPower,hcPower1,hCpower,
    hR0,hR0Quarter,haPower,haPower1,hSource⟩ :=
    exists_first_log_uniform_source_universal_pointwise_boundary_gradient_power
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  obtain ⟨Pflat,cValue,hFlat,hcValue,hcValue1,hTrace⟩ :=
    exists_actual_native_continuous_pointwise_trace_value_bound (m := m)
  refine ⟨Pflat,cValue,Bamp,cPower,Cpower,R0,aPower,hFlat,hcValue,hcValue1,
    hBamp,hcPower,hcPower1,hCpower,hR0,hR0Quarter,haPower,haPower1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,hPower⟩ :=
    hSource b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  let Core := interior Kdatum ∩ HalfSpace.upper (m+1)
  let H := nativeChartDatumH2 (A0.chart aChart) hEi f0 hf0 η
  let f := fun y => η y*f0 ((A0.chart aChart).symm y)
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  have hCore : IsOpen Core := isOpen_interior.inter (HalfSpace.isOpen_upper (m+1))
  obtain ⟨hvcCore,hvcAE,hvcGrad,hvcFirst⟩ :=
    actual_native_chart_C1_representative_and_first_fields_on_core A0 aChart hEi f0 hf0 U G hG
      htrace ξ η hξtarget Kdatum hKt (fun y hy => (hξcore y hy).self_of_nhds)
      (fun y hy => (hηcore y hy).self_of_nhds) W hW v hv hva Core hCore inter_subset_right
      (inter_subset_left.trans interior_subset)
  have hFirst := actual_native_C1_first_fields_ae_on_open_upper_core (W+H) vc Core hCore
    inter_subset_right hvcCore hvcAE
  refine ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,?_⟩
  intro z R hR hRR0 hBall4 hχ hOrth
  let P := joinTangentialNormal (z,0)
  let Olocal := ball P R ∩ HalfSpace.upper (m+1)
  have hPnormal : P (Fin.last m) = 0 := by simp only [P,joinTangentialNormal_last]
  have hPflat : Pflat P = P := by rw [hFlat P]; simp only [P,split_joinTangentialNormal]
  have hPcore : P ∈ Kdatum := hBall4 (mem_ball_self (by positivity))
  have hηP : η P = 1 := (hηcore P hPcore).self_of_nhds
  have hBallInterior : ball P (4*R) ⊆ interior Kdatum :=
    isOpen_ball.subset_interior_iff.mpr hBall4
  have hORCore : Olocal ⊆ Core := by
    intro x hx
    exact ⟨hBallInterior (ball_subset_ball (by linarith only [hR] : R ≤ 4*R) hx.1),hx.2⟩
  have hNormalCap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P R →
      |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ Bamp := by
    filter_upwards [hFirst (Fin.last m),hCoreCap (Fin.last m),
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with x hi hc hxU hx
    have hxCore := hORCore ⟨hx,hxU⟩
    rw [←hi hxCore,←PDE.gradient_apply_eq_partialDeriv vc x (Fin.last m)]
    exact hc hxCore.1
  have hRep : vc =ᵐ[domainMeasure (m+1) Olocal]
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) :=
    hvcAE.filter_mono (ae_mono (domainMeasure_le hORCore))
  have hValue := hTrace W H hW0 f hf hfc
    (nativeChartDatumH2_base_ae (A0.chart aChart) hEi f0 hf0 η)
    z R Bamp hR hBamp.le hNormalCap vc (hvc.continuousOn.mono hORCore) hRep
  have hLimit := actual_upper_trace_limit_of_height_value_error vc f hf.continuous Pflat P
    hPflat hPnormal (cValue*R) Bamp (mul_pos hcValue hR) hBamp.le hValue
  refine ⟨hValue,?_,hPower z R hR hRR0 hBall4 hχ hOrth⟩
  simpa only [f,hηP,one_mul] using hLimit

end WeightedCalderon.CriticalRegularity
