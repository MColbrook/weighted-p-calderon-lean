module
public import SourceUniversalBoundaryGradientPower
public import ContinuousOpenRangeConsequences
public import SourceUniversalBoundaryGradientPowerAlternative
public import ForcedDropVectorPowerRange
public import SourceJointAnnulusFullNormalSystem
public import SourceNoncriticalBoundaryFullGradientPower
public import NativeClassicalGradientRanges
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! The true original-weight capped PDE boundary gradient power is pointwise
for the SAME actual classical representative on the open upper core. Its
continuity is derived from actual C1; positive-volume open uniqueness upgrades
the actual AE bound. The same centre gives true two-point oscillation, preserving
the exponent and all state-independent constants. This does not yet assert a
closed-boundary or pairwise Holder extension. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_universal_pointwise_boundary_gradient_power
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
    ∃ (Bamp cPower Cpower R0 : ℝ) (aPower : ℝ≥0),
      0 < Bamp ∧ 0 < cPower ∧ cPower ≤ 1 ∧ 0 < Cpower ∧
      0 < R0 ∧ R0 ≤ 1/4 ∧ 0 < aPower ∧ aPower < 1 ∧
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
            (∀ y ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
              ‖gradient vc y-d‖ ≤ Cpower*Bamp*(r/R)^(aPower : ℝ)) ∧
            ∀ x ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
              ∀ y ∈ ball (joinTangentialNormal (z,0)) r ∩ HalfSpace.upper (m+1),
                ‖gradient vc x-gradient vc y‖ ≤ 2*Cpower*Bamp*(r/R)^(aPower : ℝ) := by
  classical
  obtain ⟨b,hb,hbc,hWeight,hRest⟩ :=
    exists_original_weight_source_universal_boundary_gradient_power
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 γ f0 O hO hclO hγ hγpos
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨b,hb,hbc,hWeight,?_⟩
  obtain ⟨Bamp,cPower,Cpower,R0,aPower,hBamp,hcPower,hcPower1,hCpower,
    hR0,hR0Quarter,haPower,haPower1,hSource⟩ := hRest
  refine ⟨Bamp,cPower,Cpower,R0,aPower,hBamp,hcPower,hcPower1,hCpower,
    hR0,hR0Quarter,haPower,haPower1,?_⟩
  intro ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,hPower⟩ :=
    hSource ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  let vc := fun y => v ((A0.chart aChart).symm y)
  let Core := interior Kdatum ∩ HalfSpace.upper (m+1)
  have hCore : IsOpen Core := isOpen_interior.inter (HalfSpace.isOpen_upper (m+1))
  have hCont := actual_continuousOn_gradient_of_C1_open_core vc Core hCore hvc
  refine ⟨W,v,Gc,hW0,hW,hv,hGc,hva,hGa,hDv,hvc,hCoreCap,?_⟩
  intro z R hR hRR0 hBall4 hχ hOrth r hr hrSmall
  let P := joinTangentialNormal (z,0)
  let Or := ball P r ∩ HalfSpace.upper (m+1)
  have hOr : IsOpen Or := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hrR : r ≤ R := hrSmall.trans (mul_le_of_le_one_left hR.le hcPower1)
  have hBallInterior : ball P (4*R) ⊆ interior Kdatum :=
    isOpen_ball.subset_interior_iff.mpr hBall4
  have hOrCore : Or ⊆ Core := by
    intro x hx
    exact ⟨hBallInterior (ball_subset_ball (by linarith only [hrR,hR] : r ≤ 4*R) hx.1),hx.2⟩
  obtain ⟨d,hd⟩ := hPower z R hR hRR0 hBall4 hχ hOrth r hr hrSmall
  have hUpper := (ae_restrict_iff' isOpen_ball.measurableSet).mp hd
  have hAE : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), y ∈ Or →
      ‖gradient vc y-d‖ ≤ Cpower*Bamp*(r/R)^(aPower : ℝ) :=
    hUpper.mono (fun y hy he => hy he.1)
  obtain ⟨hBound,hOsc⟩ := actual_open_pointwise_range_and_oscillation_of_ae
    Or (HalfSpace.upper (m+1)) hOr inter_subset_right (gradient vc) (hCont.mono hOrCore)
    d (Cpower*Bamp*(r/R)^(aPower : ℝ)) hAE
  refine ⟨d,hBound,?_⟩
  intro x hx y hy
  exact (hOsc x hx y hy).trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
