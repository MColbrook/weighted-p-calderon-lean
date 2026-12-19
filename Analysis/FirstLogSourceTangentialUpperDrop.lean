module

public import FirstLogActualSourceTangentialUpperDrop
public import UniformCoefficientSourceAllGradientRows
public import FirstLogChartSourceBudgets

/-! First-log uniform adaptation by Codex AI of the attributed
genuine ANY original exp(b)-weighted capped weak affine state to tangential strict upper drop, with NO source-system/H2/test/energy/initial-small-set premise. Actual nonlinear boundary H2, Piola matching, all native chain rows and own-load cancellation are constructed internally before every local amplitude/component/center/radius. One H2 chart graph is retained, with literal lower-order pullback of the SAME physical source. Local physical/component amplitude and the smooth face upper bound remain explicit; full closure and large-datum completion are separate. Codex AI, reuse attributed accepted source-native H2/Piola and actual De Giorgi iteration. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open Metric SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_actual_weighted_source_tangential_upper_drop {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin A0.N) (hE : ContDiff ℝ 2 (fun x => A0.chart a x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart a).symm y))
    (p : ℝ) (hp : 1 < p) (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (N : ℝ) (hN : 0≤N)
    (ξ η χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hξtarget : tsupport ξ.toFun ⊆ (A0.chart a).target)
    (hξbound : ∀ y ∈ HalfSpace.upper (m+1),|ξ.toFun y|≤1)
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart a).target) (hV : IsOpen V) (hKV : K ⊆ V)
    (hχK : tsupport χ.toFun ⊆ K)
    (hξcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1)
    (hηcore : ∀ y ∈ K,η.toFun =ᶠ[nhds y] 1)
    (hθcore : EqOn (fun y => θ y) (fun _ => 1) V)
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ (⊤ : ENNReal))
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (a0 Hamp : ℝ) (ha0 : 0 < a0) (ha0H : a0 < Hamp) :
    let f := fun y => η y*f0 ((A0.chart a).symm y)
    let H := nativeChartDatumH2 (A0.chart a) hEi f0 hf0 η
    ∃ δ kdrop : ℝ,0 < δ ∧ a0 ≤ kdrop ∧ kdrop < Hamp ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      ((wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0) →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := Ω)),
      (∀ v : H10SpaceOn (m+1) Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure (m+1) Ω)=0) →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖ ≤ N) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn ∧
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
            (A0.chart_contDiff a) (A0.chart_symm_contDiff a) (A0.chart_target_bounded a)
            (A0.chart_mem_iff_upper a) ξ hξtarget (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
              WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∧
        ∀ μ : ℝ,0 < μ → μ ≤ N+1 →
        ∀ l : Fin (m+1),l ≠ Fin.last m →
        ∀ z : EuclideanSpace ℝ (Fin (m+1)),z ∈ HalfSpace.boundary (m+1) →
        ∀ R : ℝ,0 < R → R ≤ δ → ball z (2*R) ⊆ K →
        (∀ x ∈ ball z (2*R),χ x=1) →
        (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z (2*R) →
          PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ a0*μ) →
        let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
          ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
        let Pfield := nativeH1GradientField Dom (W+H)
        let T := partialDerivCLM l (W+H);
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
          ‖chartGradientMap (A0.chart a) x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
          wkpBaseCoordinateCLM T x ≤ Hamp*μ) →
        ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (R/2) →
          wkpBaseCoordinateCLM T x ≤ kdrop*μ := by
  intro f H
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hHbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f :=
    nativeChartDatumH2_base_ae (A0.chart a) hEi f0 hf0 η
  obtain ⟨δ,kdrop,hδ,hak,hkH,hDrop⟩ := exists_first_log_uniform_source_tangential_upper_drop
    hq2 hq hqtop (A0.chart a) hE (hEi.of_le (by simp)) K V hK hKt hV hKV
      f hf J0 J1 hJ1 p (N+1) a0 hp ha0 Hamp ha0H
  obtain ⟨D0,H0,hD0,hH0,hHcap,hHess,hConstruct⟩ :=
    exists_uniform_coefficient_actual_weighted_source_all_gradient_rows A0 hΩb a hE hEi p hp f0 hf0
      N hN ξ η χ θ hξtarget hξbound K V hK hKt hV hKV hχK hξcore hηcore hθcore
  refine ⟨δ,kdrop,hδ,hak,hkH,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨W,J,C,Q,S,A,Bmat,GQ,GS,hWtrace,hWbase,hsys,hzero⟩ :=
    hConstruct b hb hbc ε L hε (by linarith only [hL]) U G hG htrace hweak hcap
  refine ⟨W,hWtrace,hWbase,?_⟩
  intro μ hμ hμN l hl z hz R hR hRδ hBall hχball hdatum Dom Pfield T hupper hTupper
  exact hDrop b hb hbc (actual_inverse_chart_first_log_budget_ae A0 a K hKt b J0 J1 hb0 hb1) μ ε L hμ hμN hε hL θ hθcore W H hWtrace hHbase J C Q S A Bmat GQ GS hsys
    l hl z hz R hR hRδ hBall hdatum hupper
    (hzero.mono (fun x hx hy => hx (hχball x hy))) hTupper

end WeightedCalderon.CriticalRegularity
