module
public import FirstLogSourceUniversalBoundaryGradientPowerAlternative
public import ForcedDropVectorPowerRange
public import SourceJointAnnulusFullNormalSystem
public import SourceNoncriticalBoundaryFullGradientPower
public import NativeClassicalGradientRanges
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! First-log uniform family; constants before EVERY b, physical-domain first jets only. Codex AI adapts with attribution the original proof. Original weight gives genuine universal boundary gradient power for ONE
actual capped weak solution representative. No force/drop/band/normal-system,
C1, Holder, value or power certificate remains as an input. The initial radius
is chosen from the real global amplitude and forcing budget BEFORE all states.
The literal finite stopping proof uses the SAME actual classical chart gradient
at every radius. Centre orthogonality and the actual chart/cutoff core are
retained explicitly; assembling a full boundary atlas is a later step.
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

theorem exists_first_log_uniform_source_universal_boundary_gradient_power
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
    ∃ (Bamp cPower Cpower R0 : ℝ) (aPower : ℝ≥0),
      0 < Bamp ∧ 0 < cPower ∧ cPower ≤ 1 ∧ 0 < Cpower ∧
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
        ∀ r : ℝ, 0 < r → r ≤ cPower*R →
          ∃ d : EuclideanSpace ℝ (Fin (m+1)),
            ∀ᵐ y ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict
              (ball (joinTangentialNormal (z,0)) r),
              ‖gradient vc y-d‖ ≤ Cpower*Bamp*(r/R)^(aPower : ℝ) := by
  classical
  intro H
  obtain ⟨Bamp,kdrop,cPower,Cgood,F,rAlt,bPower,hBamp,hkdrop,hkdrop1,hcPower,
    hcPower1,hCgood,hF,hrAlt,hrAltQuarter,hbPower,hbPower1,hSource⟩ :=
    exists_first_log_uniform_source_universal_boundary_gradient_power_alternative
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  obtain ⟨aPower,Cpower,haPower,haPower1,hCpower,hIteration⟩ :=
    exists_vector_power_range_of_strict_forcing_drop_power_alternative
      (X := EuclideanSpace ℝ (Fin (m+1)))
      (μ := domainMeasure (m+1) (HalfSpace.upper (m+1)))
      kdrop hkdrop hkdrop1 bPower hbPower hbPower1 Cgood cPower hCgood hcPower hcPower1
  let R0 : ℝ := min rAlt (Bamp/(2*F))
  have hR0 : 0 < R0 := lt_min hrAlt (by positivity)
  refine ⟨Bamp,cPower,Cpower,R0,aPower,hBamp,hcPower,hcPower1,hCpower,
    hR0,(min_le_left _ _).trans hrAltQuarter,haPower,haPower1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,hAlternative⟩ :=
    hSource b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  refine ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,?_⟩
  intro z R hR hRR0 hBall4 hχ hOrth r hr hrPower
  let P := joinTangentialNormal (z,0)
  let vc := fun y => v ((A0.chart aChart).symm y)
  have hFR : F*R < Bamp := by
    have hh : F*R ≤ Bamp/2 := by
      calc
        _ ≤ F*(Bamp/(2*F)) := mul_le_mul_of_nonneg_left
          (hRR0.trans (min_le_right _ _)) hF.le
        _ = Bamp/2 := by field_simp [hF.ne'] <;> ring
    linarith only [hh,hBamp]
  have hBallInterior : ball P (4*R) ⊆ interior Kdatum :=
    isOpen_ball.subset_interior_iff.mpr hBall4
  have hInitial (i) : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ ball P (4*R) → |gradient vc y i| ≤ Bamp :=
    (hCoreCap i).mono (fun y hy he => hy (hBallInterior he))
  have hAlt : ∀ amp rr : ℝ,0 < amp → amp ≤ Bamp → 0 < rr → rr ≤ R →
      (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∈ ball P (4*rr) → |gradient vc y i| ≤ amp) →
      amp ≤ F*rr ∨
      (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y ∈ ball P (rr/2) → |gradient vc y i| ≤ kdrop*amp) ∨
      ∀ s : ℝ,0 < s → s ≤ cPower*rr →
        ∃ d : EuclideanSpace ℝ (Fin (m+1)),
          ∀ᵐ y ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict (ball P s),
            ‖gradient vc y-d‖ ≤ Cgood*amp*(s/rr)^(bPower : ℝ) := by
    intro amp rr hamp hampB hrr hrrR hCap
    have hSmall : ball P (4*rr) ⊆ ball P (4*R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_left hrrR (by norm_num))
    exact hAlternative amp hamp hampB z rr hrr
      (hrrR.trans (hRR0.trans (min_le_left _ _))) (hSmall.trans hBall4)
      (fun y hy => hχ y (hSmall hy)) hOrth hCap
  exact hIteration (gradient vc) P Bamp F R Bamp hBamp le_rfl hF.le hR hFR
    hInitial hAlt r hr hrPower

end WeightedCalderon.CriticalRegularity
