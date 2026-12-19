module

public import SourceSmallDatumAllComponentAlternative
public import SourceExtension

/-! ORIGINAL local positive gamma, SAME actual capped H1 weak source, and the
exhaustive ALL-component small-center-datum boundary alternative. Actual compact
log extension and all-H10 integrable weak flux transfer are constructed. One
actual H2 pullback gives either a normal noncritical collar OR strict drop of
EVERY component. No extension/H2/system/test/energy/initial-small-set/geometry/
datum-modulus certificate is supplied. Fixed alignment, actual global N,
local component caps, small center datum and intrinsic radius remain explicit.
Large-center datum and original closure C1-alpha remain separate.
Codex AI, reuse attributed genuine source/log calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_small_datum_all_component_alternative {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q≠(⊤ : ENNReal))
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ ∞ (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (γ f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O) (hclO : closure Ω ⊆ O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O,0 < γ x) (hf0 : ContDiff ℝ ∞ f0)
    (N : ℝ) (hN : 0≤N)
    (ξ η χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A0.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart a).target) (hV : IsOpen V) (hKV : K ⊆ V)
    (hχK : tsupport χ.toFun ⊆ K)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (hθcore : EqOn (fun y => θ y) (fun _ => 1) V) :
    ∃ b : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x ∈ Ω,Real.exp (b x)=γ x) ∧
    let f := fun y => η y*f0 ((A0.chart a).symm y)
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ Bamp κ kdrop δtan Cscale r0 : ℝ,
      0 < Bamp ∧ 0 < κ ∧ κ < kdrop ∧ kdrop < 1 ∧
      0 < δtan ∧ 0 < Cscale ∧ 0 < r0 ∧
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p γ ε L U v)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U v x
          ∂domainMeasure (m+1) Ω)=0) →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖ ≤ N) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff a) (A0.chart_symm_contDiff a) (A0.chart_target_bounded a)
            (A0.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
              WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        ∀ μ : ℝ,0 < μ → μ ≤ Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0 < R → R ≤ r0 → R ≤ μ/Cscale →
        ball (joinTangentialNormal (z,0)) (2*R) ⊆ K →
        (∀ x ∈ ball (joinTangentialNormal (z,0)) (2*R),χ x=1) →
        (∀ i : Fin (m+1),i ≠ Fin.last m →
          ⟪chartGradientMap (A0.chart a) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
            chartGradientMap (A0.chart a) (joinTangentialNormal (z,0))
              (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
        ‖smoothTangentDatumField f (Fin.last m) (joinTangentialNormal (z,0))‖ ≤ δtan*μ →
        (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (2*R) →
            |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            κ*μ ≤ |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|) ∨
        (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ kdrop*μ) := by
  obtain ⟨b,Vb,hb,hbc,_hsupp,_hVb,hclVb,_hVbO,heq,_hbexp,_hpos⟩ :=
    WeightedCalderon.Extension.exists_compact_log_extension (closure Ω) O
      hΩb.isCompact_closure hO hclO γ hγ hγpos
  have hWeight : ∀ x ∈ Ω,Real.exp (b x)=γ x :=
    fun x hx => heq x (hclVb (subset_closure hx))
  have hweight : (fun x => Real.exp (b x))=ᵐ[domainMeasure (m+1) Ω] γ := by
    filter_upwards [ae_restrict_mem A0.isOpen.measurableSet] with x hx
    exact hWeight x hx
  refine ⟨b,hb,hbc,hWeight,?_⟩
  intro f H
  obtain ⟨Bamp,κ,kdrop,δtan,Cscale,r0,hBamp,hκ,hκdrop,hkdrop,hδtan,hCscale,hr0,hSource⟩ :=
    exists_weighted_source_small_datum_all_component_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp b f0 hb hbc hf0 N hN ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨Bamp,κ,kdrop,δtan,Cscale,r0,hBamp,hκ,hκdrop,hkdrop,hδtan,hCscale,hr0,?_⟩
  intro ε L hε hL U G hG htrace hweak hcap
  have hweakB : ∀ v : H10SpaceOn (m+1) Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
        (domainMeasure (m+1) Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
        ∂domainMeasure (m+1) Ω)=0 := by
    intro v
    have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v
        =ᵐ[domainMeasure (m+1) Ω] nativeCappedFluxPair p γ ε L U v := by
      filter_upwards [hweight] with x hx
      simp only [nativeCappedFluxPair,hx]
    exact ⟨(hweak v).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hweak v).2⟩
  exact hSource ε L hε hL U G hG htrace hweakB hcap

end WeightedCalderon.CriticalRegularity
