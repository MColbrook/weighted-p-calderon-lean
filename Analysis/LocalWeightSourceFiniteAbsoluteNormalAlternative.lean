module

public import SourceFiniteAbsoluteNormalAlternative
public import SourceExtension

/-! ORIGINAL local smooth positive weight: genuine FINITE NORMAL-drop alternative
for the SAME raw H1 source, every p>1, including p=n and both regimes.
The actual compact logarithmic extension and all-test AE flux transfer are
constructed. For fixed 0<delta<1, constants c,kappa,Cscale precede all caps/states/
amplitudes/centers/radii, and the actual finite wide-cap iteration yields UNKNOWN
ABS-normal collar OR |Nactual|<=delta*mu on ball(c*R). No finite-step, normal
collar, small-set, graph or PDE certificate is supplied; true source/cutoffs,
alignment and component bounds remain. Codex AI;
adapted with attribution from LocalWeightSourceUniversalAbsoluteNormalAlternative
and the imported genuine finite source proof. This is NORMAL-only, not full
gradient boundary Holder or the full manuscript. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_finite_absolute_normal_alternative {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q≠(⊤ : ENNReal))
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ ∞ (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (γ f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O) (hclO : closure Ω⊆O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x∈O,0<γ x) (hf0 : ContDiff ℝ ∞ f0)
    (N δ : ℝ) (hN : 0≤N) (hδ : 0<δ) (hδ1 : δ<1)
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
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x∈Ω,Real.exp (b x)=γ x) ∧
    let f := fun y => η y*f0 ((A0.chart a).symm y)
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ D0 H0 Bamp κ c Cscale : ℝ,0 < D0 ∧ 0 < H0 ∧
      0<Bamp ∧ 0<κ ∧ 0<c ∧ c≤1 ∧ 0<Cscale ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) H) x‖≤D0) ∧
      (∀ k l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|nativeTangentDatumRow H k l j x|≤H0) ∧
      ∀ ε L : ℝ,0 < ε → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p γ ε L U v) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U v x ∂domainMeasure (m+1) Ω)=0) →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤N) →
      ∃ (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (C : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn ∧
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
          (A0.chart_contDiff a) (A0.chart_symm_contDiff a) (A0.chart_target_bounded a)
          (A0.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
      NativeFullNormalRowSystemOn (A0.chart a) p ε L b K θ W H J C Q S A B GQ GS ∧
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ y=1 → nativeFluxOwnLoad Q y=0) ∧
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈K →
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp) ∧
      ∀ μ : ℝ,0<μ → μ≤Bamp →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0<R → R≤1/4 → R≤μ/Cscale →
      ball (joinTangentialNormal (z,0)) (4*R)⊆K →
      (∀ x∈ball (joinTangentialNormal (z,0)) (4*R),χ x=1) →
      (∀ i : Fin (m+1),i≠Fin.last m →
        ⟪chartGradientMap (A0.chart a) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap (A0.chart a) (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤μ) →
      let T := partialDerivCLM (Fin.last m) (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (c*R) → κ*μ≤|wkpBaseCoordinateCLM T x|) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (c*R) → |wkpBaseCoordinateCLM T x|≤δ*μ) := by
  obtain ⟨b,Vb,hb,hbc,_hsupp,_hVb,hclVb,_hVbO,heq,_hbexp,_hpos⟩ :=
    WeightedCalderon.Extension.exists_compact_log_extension (closure Ω) O
      hΩb.isCompact_closure hO hclO γ hγ hγpos
  have hWeight : ∀ x∈Ω,Real.exp (b x)=γ x :=
    fun x hx => heq x (hclVb (subset_closure hx))
  have hweight : (fun x => Real.exp (b x))=ᵐ[domainMeasure (m+1) Ω] γ := by
    filter_upwards [ae_restrict_mem A0.isOpen.measurableSet] with x hx
    exact hWeight x hx
  refine ⟨b,hb,hbc,hWeight,?_⟩
  intro H
  obtain ⟨D0,H0,Bamp,κ,c,Cscale,hD0,hH0,hBamp,hκ,hc,hc1,
      hCscale,hHcap,hHess,hSource⟩ :=
    exists_weighted_source_finite_absolute_normal_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp b f0 hb hbc hf0 N δ hN hδ hδ1 ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨D0,H0,Bamp,κ,c,Cscale,hD0,hH0,hBamp,hκ,hc,hc1,
    hCscale,hHcap,hHess,?_⟩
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
