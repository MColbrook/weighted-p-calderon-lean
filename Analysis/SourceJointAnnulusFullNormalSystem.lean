module
public import SourceUniversalJointAnnulusAlternative
public import SourceFullNormalSystem

/-! ORIGINAL gamma constructs the true full-normal weak equation AND the
universal forcing/drop/JOINT-annulus alternative on the SAME actual H2 graph.
The compact logarithm is chosen before states; every test's real integrability
and weak equation are transported by actual weight equality on Omega.
The full-normal source constructor is then identified with the universal
alternative graph by genuine native H2 lower-order injectivity.
No H2, altered weak equation, coefficient/load or active-annulus certificate is
supplied. All p>1 and original amplitude/radius quantifiers are retained.
Codex AI; attributed accepted source constructors. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_joint_annulus_full_normal_system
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
    ∃ Bamp Dscale θBand kdrop c Cscale r0 H0 : ℝ,
      0 < Bamp ∧ 1 ≤ Dscale ∧ 0 < θBand ∧ θBand ≤ 1 ∧
      0 < kdrop ∧ kdrop < 1 ∧ 0 < c ∧ c ≤ 1/4 ∧
      0 < Cscale ∧ 0 < r0 ∧ r0 ≤ 1/4 ∧ 0 < H0 ∧
      (∀ k l j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H k l j x| ≤ H0) ∧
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
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
        lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1≤2) W=
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff aChart) (A0.chart_symm_contDiff aChart)
            (A0.chart_target_bounded aChart) (A0.chart_mem_iff_upper aChart)
            ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈Kdatum →
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp) ∧
        NativeFullNormalSystemOn (A0.chart aChart) p ε L b Kdatum θcut W H J CJ Q S A B GQ GS ∧
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), χ x = 1 → nativeFluxOwnLoad Q x = 0) ∧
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
        (amp ≤ Cscale*R) ∨
        (∀ i, ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ ball (joinTangentialNormal (z,0)) (R/2) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y| ≤ kdrop*amp) ∨
        let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
          ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
        let Z := nativeH1GradientField D (W+H)
        let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
        ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          y ∈ ball (joinTangentialNormal (z,0)) (c*R) →
          θBand*(Dscale*amp) ≤ ‖chartGradientMap (A0.chart aChart) y (Z.val (baseIndex (m+1) 1) y)‖ ∧
          ‖chartGradientMap (A0.chart aChart) y (Z.val (baseIndex (m+1) 1) y)‖ ≤ Dscale*amp ∧
          θBand*(Dscale*amp) ≤ ‖chartGradientMap (A0.chart aChart) y (Zref.val (baseIndex (m+1) 1) y)‖ ∧
          ‖chartGradientMap (A0.chart aChart) y (Zref.val (baseIndex (m+1) 1) y)‖ ≤ Dscale*amp := by
  classical
  obtain ⟨b,hb,hbc,hWeight,hRest⟩ :=
    exists_original_weight_source_universal_joint_annulus_or_component_drop
      A0 hΩb hΩne aChart hE hEi p θpde hp hθpde hθpde1 γ f0 O hO hclO hγ hγpos
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 ξ η χ θcut hξtarget hξbound
      Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨b,hb,hbc,hWeight,?_⟩
  intro H
  obtain ⟨Bamp,Dscale,θBand,kdrop,c,Cscale,r0,hBamp,hDscale,hθBand,hθBand1,
    hkdrop,hkdrop1,hc,hcQuarter,hCscale,hr0,hr0Quarter,hJointSource⟩ := hRest
  obtain ⟨D0,H0,hD0,hH0,hHcap,hHess,hSysSource⟩ :=
    exists_actual_weighted_source_full_normal_system A0 hΩb aChart
      (hE.of_le (by simp)) hEi p hp b f0 hb hbc hf0 Ncap hNcap
      ξ η χ θcut hξtarget hξbound Kdatum V hKdatum hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨Bamp,Dscale,θBand,kdrop,c,Cscale,r0,H0,hBamp,hDscale,hθBand,hθBand1,
    hkdrop,hkdrop1,hc,hcQuarter,hCscale,hr0,hr0Quarter,hH0,hHess,?_⟩
  intro ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  obtain ⟨W,hW0,hW,hRange,hAlt⟩ :=
    hJointSource ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hWeightAE : ∀ᵐ x ∂domainMeasure (m+1) Ω, Real.exp (b x) = γ x := by
    filter_upwards [ae_restrict_mem A0.isOpen.measurableSet] with x hx
    exact hWeight x hx
  have hWeakB : ∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) Ω) = 0 := by
    intro w
    have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w
        =ᵐ[domainMeasure (m+1) Ω] nativeCappedFluxPair p γ ε L U w := by
      filter_upwards [hWeightAE] with x hx
      simp only [nativeCappedFluxPair,hx]
    exact ⟨(hWeak w).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hWeak w).2⟩
  obtain ⟨Ws,J,CJ,Q,S,A,B,GQ,GS,hWs0,hWs,hSys,hZero⟩ :=
    hSysSource ε L hε (zero_lt_one.trans_le hL) U G hG htrace hWeakB hGlobal
  have hSame : Ws = W := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    exact hWs.trans hW.symm
  rw [hSame] at hSys
  exact ⟨W,J,CJ,Q,S,A,B,GQ,GS,hW0,hW,hRange,hSys,hZero,hAlt⟩

end WeightedCalderon.CriticalRegularity
