module

public import FirstLogSourceWideUniversalAbsoluteNormalAlternative
public import FiniteNormalDropIteration
public import CappedWeakSignSymmetry
public import NativeChartDatumSign

/-! First-log uniform adaptation by Codex AI; fixed Dcap=1/delta before EVERY b, only physical-domain first jets. Original finite measured iteration retained with attribution.
 Genuine FINITE actual normal-amplitude iteration for ONE raw source.
For every fixed target 0<delta<1, choose Dcap=1/delta ONCE. The derived
wide two-sign ALL-center source alternative has constants before every cap/state.
As long as the normal amplitude M>=delta*mu, the original component cap mu
implies the true widened cap Dcap*M. Actual finite measured iteration constructs
a fixed radius factor c>0 and genuine UNKNOWN ABS-normal collar OR
|Nactual|<=delta*mu there. No varying-constant iteration or finite-drop certificate
is supplied. The SAME canonical W/H and Bamp survive all steps.
Codex AI; exact actual source and finite power
iteration reused with attribution from the imported proved modules. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_weighted_source_finite_absolute_normal_alternative {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q≠(⊤ : ENNReal))
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ ∞ (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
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
    let f := fun y => η y*f0 ((A0.chart a).symm y)
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ D0 H0 Bamp κ c Cscale : ℝ,0 < D0 ∧ 0 < H0 ∧
      0<Bamp ∧ 0<κ ∧ 0<c ∧ c≤1 ∧ 0<Cscale ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) H) x‖≤D0) ∧
      (∀ k l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|nativeTangentDatumRow H k l j x|≤H0) ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0 < ε → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure (m+1) Ω)=0) →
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
  classical
  intro f H
  let Dcap : ℝ := 1/δ
  have hDcap : 1≤Dcap := by
    dsimp only [Dcap]
    exact (le_div_iff₀ hδ).mpr (by linarith only [hδ1])
  obtain ⟨D0,H0,Bamp,κ0,qdrop,Cscale,hD0,hH0,hBamp,hκ0,hκq,hqdrop,hCscale,
      hHcap,hHess,hSource⟩ :=
    exists_first_log_uniform_weighted_source_wide_universal_absolute_normal_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp f0 hf0 J0 J1 hJ1 N Dcap hN hDcap ξ η χ θ hξtarget hξbound
        K V hK hKt hV hKV hχK hξcore hηcore hθcore
  obtain ⟨c,κsmall,hc,hc1,hκsmall,hIter⟩ :=
    exists_finite_normal_drop_constants (X := EuclideanSpace ℝ (Fin (m+1)))
      κ0 qdrop δ Cscale hκ0 hκq hqdrop hδ hδ1 hCscale
  refine ⟨D0,H0,Bamp,κsmall,c,Cscale,hD0,hH0,hBamp,hκsmall,hc,hc1,hCscale,
    hHcap,hHess,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨W,J,C,Q,S,A,Bmat,GQ,GS,hWtrace,hW,hSys,hZero,hNativeCap,hAlternative⟩ :=
    hSource b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  refine ⟨W,J,C,Q,S,A,Bmat,GQ,GS,hWtrace,hW,hSys,hZero,hNativeCap,?_⟩
  intro μ hμ hμB z R hR hRquarter hRadius hBall hχBall hOrth hLocal T
  let P := joinTangentialNormal (z,0)
  apply hIter (domainMeasure (m+1) (HalfSpace.upper (m+1))) P
    (fun x => wkpBaseCoordinateCLM T x) μ R hμ hR hRadius
  · intro M r hM hMμ hδM hr hrR hrM hMcap
    have hWide : μ≤Dcap*M := by
      have hh : μ≤M/δ := (le_div_iff₀ hδ).mpr (by nlinarith only [hδM])
      exact hh.trans_eq (by dsimp only [Dcap];ring)
    have hIncl : ball P (4*r)⊆ball P (4*R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_left hrR (by norm_num))
    have hBallr : ball P (4*r)⊆K := hIncl.trans hBall
    have hχr : ∀ x∈ball P (4*r),χ x=1 := fun x hx => hχBall x (hIncl hx)
    have hCapr (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P (4*r) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*M := by
      filter_upwards [hLocal i] with x hx he
      exact (hx (hIncl he)).trans hWide
    exact hAlternative M hM (hMμ.trans hμB) z r hr (hrR.trans hRquarter)
      hrM hBallr hχr hOrth hCapr hMcap
  · exact hLocal (Fin.last m)

end WeightedCalderon.CriticalRegularity
