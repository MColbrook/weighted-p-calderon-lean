module

public import FirstLogWideUniversalNormalExhaustive
public import UniformCoefficientSourceFullNormalRows
public import FirstLogChartSourceBudgets

/-! First-log uniform adaptation by Codex AI. Constants before EVERY b; only physical Omega budgets enter via genuine inverse-chart QMP. Attributed accepted proof retained.
 Genuine raw weighted H1 source constructs ONE canonical H2 W, full native rows, SAME Bamp and the ALL-center NORMAL alternative at the OWN normal amplitude mu under a FIXED wider component cap Dcap*mu. The actual normal cap mu is separate; real center alignment is retained for the small branch. No PDE/graph/annulus/energy/initial-set/alternative certificate is supplied. Constants precede cap/state/amplitude/radius choices. Codex AI, adapted with attribution from SourceLargeDatumNormalAlternative and the actual imported raw-source graph construction. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_weighted_source_wide_universal_normal_alternative {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q≠(⊤ : ENNReal))
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ ∞ (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (N Dcap : ℝ) (hN : 0≤N) (hDcap : 1≤Dcap)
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
    ∃ D0 H0 Bamp κ kdrop Cscale : ℝ,0 < D0 ∧ 0 < H0 ∧
      0<Bamp ∧ 0<κ ∧ κ<kdrop ∧ kdrop<1 ∧ 0<Cscale ∧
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
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (4*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ) →
      let T := partialDerivCLM (Fin.last m) (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → κ*μ≤wkpBaseCoordinateCLM T x) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → wkpBaseCoordinateCLM T x≤kdrop*μ) := by
  intro f H
  obtain ⟨D0,H0,hD0,hH0,hHcap,hHess,hSource⟩ :=
    exists_uniform_coefficient_actual_weighted_source_full_normal_rows A0 hΩb a (hE.of_le (by simp)) hEi
      p hp f0 hf0 N hN ξ η χ θ hξtarget hξbound K V hK hKt hV hKV
      hχK hξcore hηcore hθcore
  obtain ⟨B,hB,hGeom⟩ := exists_actual_compact_chart_gradient_range (A0.chart a)
    (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt
  let Bamp : ℝ := B*N+1
  have hBamp : 0<Bamp := by dsimp only [Bamp];positivity
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  have hHbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f :=
    nativeChartDatumH2_base_ae (A0.chart a) hEi f0 hf0 η
  obtain ⟨κ,kdrop,Cscale,hκ,hκd,hdrop,hCscale,hAlternative⟩ :=
    exists_first_log_uniform_wide_universal_normal_exhaustive_alternative hq2 hqtop hq
      (A0.chart a) hE hEi K V hK hKt hV hKV f hf hfc J0 J1 hJ1
        p Bamp H0 Dcap hp hH0.le hDcap
  refine ⟨D0,H0,Bamp,κ,kdrop,Cscale,hD0,hH0,hBamp,hκ,hκd,hdrop,
    hCscale,hHcap,hHess,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨W,J,C,Q,S,A,Bmat,GQ,GS,hWtrace,hW,hSys,hZero⟩ :=
    hSource b hb hbc ε L hε (zero_lt_one.trans_le hL) U G hG htrace hweak hcap
  have hNative := actual_chart_full_gradient_range_of_physical_cap A0 hΩb a hEi f0 hf0
    U G hG htrace ξ η hξtarget K hKt hξcore hηcore B N hB.le hGeom hcap W hW
  have hNativeCap : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),y∈K →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) y‖≤Bamp := by
    filter_upwards [hNative] with y hy he
    exact (hy he).trans (by dsimp only [Bamp];linarith)
  refine ⟨W,J,C,Q,S,A,Bmat,GQ,GS,hWtrace,hW,hSys,hZero,hNativeCap,?_⟩
  intro μ hμ hμB z R hR hRquarter hRadius hBall hχBall hOrth hLocal hLocalN
  have hOwn : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ ball (joinTangentialNormal (z,0)) (4*R) → nativeFluxOwnLoad Q x=0 := by
    filter_upwards [hZero] with x hx he
    exact hx (hχBall x he)
  exact hAlternative b hb hbc (actual_inverse_chart_first_log_budget_ae A0 a K hKt b J0 J1 hb0 hb1) μ ε L hμ hμB hε hL θ hθcore W H hHbase J C Q S A Bmat GQ GS
    hSys hWtrace (hHess (Fin.last m)) z R hR hRquarter hRadius hBall hOrth hLocal hLocalN hOwn

end WeightedCalderon.CriticalRegularity
