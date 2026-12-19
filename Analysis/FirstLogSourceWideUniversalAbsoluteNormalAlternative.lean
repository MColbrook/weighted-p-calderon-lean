module

public import FirstLogSourceWideUniversalNormalAlternative
public import CappedWeakSignSymmetry
public import NativeChartDatumSign

/-! First-log uniform adaptation by Codex AI. Constants before EVERY b; only physical-domain first jets. Both signs use SAME coefficient and genuine SAME H2 graph. Attributed original proof retained.
 Genuine actual TWO-SIGN ALL-center normal alternative for the SAME raw source at OWN normal amplitude mu with FIXED wider component cap Dcap*mu. Actual odd flux transports the whole weak law, affine trace and caps. Native H2 graph uniqueness identifies negative W/H. Both signs retain the SAME min Bamp before every mu; normal cap mu is separate from all-component cap Dcap*mu. Actual normal center alignment is retained; no center-datum magnitude condition remains. Author: Codex AI; SAME-source sign/graph proof adapted with attribution from SourceLargeDatumAbsoluteNormalAlternative and its imported genuine sign transport. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_weighted_source_wide_universal_absolute_normal_alternative {m : ℕ} [Fact (0 < m+1)]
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
        x∈ball (joinTangentialNormal (z,0)) (R/2) → κ*μ≤|wkpBaseCoordinateCLM T x|) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/2) → |wkpBaseCoordinateCLM T x|≤kdrop*μ) := by
  classical
  intro f H
  let f0m := fun x => -f0 x
  have hf0m : ContDiff ℝ ∞ f0m := hf0.neg
  let fm := fun y => η y*f0m ((A0.chart a).symm y)
  let Hm := nativeChartDatumH2 (A0.chart a) hEi f0m hf0m η
  obtain ⟨D0,H0,Bp,κp,tp,Csp,hD0,hH0,hBp,hκp,hκptp,htp,hCsp,
      hHcap,hHess,hPlus⟩ :=
    exists_first_log_uniform_weighted_source_wide_universal_normal_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp f0 hf0 J0 J1 hJ1 N Dcap hN hDcap ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore
  obtain ⟨_D0m,_H0m,Bm,κm,tm,Csm,_hD0m,_hH0m,hBm,hκm,hκmtm,htm,hCsm,
      _hHcapm,_hHessm,hMinus⟩ :=
    exists_first_log_uniform_weighted_source_wide_universal_normal_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp f0m hf0m J0 J1 hJ1 N Dcap hN hDcap ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore
  let Bamp : ℝ := min Bp Bm
  let κ : ℝ := min κp κm
  let kdrop : ℝ := max tp tm
  let Cscale : ℝ := Csp+Csm+2
  have hBamp : 0<Bamp := lt_min hBp hBm
  have hκ : 0<κ := lt_min hκp hκm
  have hκd : κ<kdrop :=
    (lt_of_le_of_lt (min_le_left _ _) hκptp).trans_le (le_max_left _ _)
  have hdrop : kdrop<1 := max_lt htp htm
  have hCscale : 0<Cscale := by dsimp only [Cscale];positivity
  have hCsP : Csp≤Cscale := by dsimp only [Cscale];linarith only [hCsm]
  have hCsM : Csm≤Cscale := by dsimp only [Cscale];linarith only [hCsp]
  have hHneg : Hm= -H := nativeChartDatumH2_neg (A0.chart a) hEi f0 hf0 η
  have hfm : fm= -f := by
    funext y
    change η y*(-f0 ((A0.chart a).symm y))= -(η y*f0 ((A0.chart a).symm y))
    ring
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hTangentNeg : smoothTangentDatumField fm (Fin.last m)=
      -smoothTangentDatumField f (Fin.last m) := by
    rw [hfm]
    exact smoothTangentDatumField_neg f hf (Fin.last m)
  refine ⟨D0,H0,Bamp,κ,kdrop,Cscale,hD0,hH0,hBamp,hκ,hκd,hdrop,
    hCscale,hHcap,hHess,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨Wp,Jp,Cp,Qp,Sp,Ap,Bmatp,GQp,GSp,hWptrace,hWp,hSysp,hZerop,hCapp,hAltp⟩ :=
    hPlus b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  have hGm := native_datum_base_neg_ae G f0 hG
  have htracem := native_affine_trace_neg U G htrace
  have hweakm := native_capped_weak_equation_neg p (fun x => Real.exp (b x)) ε L U hweak
  have hcapm := native_gradient_cap_neg U N hcap
  obtain ⟨Wm,Jm,Cm,Qm,Sm,Am,Bmatm,GQm,GSm,hWmtrace,hWm,_hSysm,_hZerom,hCapm,hAltm⟩ :=
    hMinus b hb hbc hb0 hb1 ε L hε hL (-U) (-G) hGm htracem hweakm hcapm
  have hInput :
      (⟨(-U)-(-G),htracem⟩ : H10SpaceOn (m+1) Ω)=
        -(⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) := by
    apply Subtype.ext
    change (-U)-(-G)= -(U-G)
    abel
  have hWlow : lowerOrderCLM (by omega : 1≤2) Wm=
      -(lowerOrderCLM (by omega : 1≤2) Wp) := by
    rw [hWm,hWp,hInput,map_neg]
    rfl
  have hWneg : Wm= -Wp := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    simpa only [map_neg] using hWlow
  have hZneg : Wm+Hm= -(Wp+H) := by rw [hWneg,hHneg];module
  have hGradNeg : wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (Wm+Hm))=
      -(wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (Wp+H))) := by
    simp only [hZneg,map_neg]
  have hDneg (i : Fin (m+1)) :
      partialDerivCLM i (Wm+Hm)= -(partialDerivCLM i (Wp+H)) := by
    rw [hZneg,map_neg]
  have hDrep (i : Fin (m+1)) :
      (wkpBaseCoordinateCLM (partialDerivCLM i (Wm+Hm)) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => -wkpBaseCoordinateCLM (partialDerivCLM i (Wp+H)) x := by
    rw [hDneg i,map_neg]
    exact Lp.coeFn_neg _
  have hCapBoth : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (Wp+H)) x‖≤Bamp := by
    filter_upwards [hCapp,hCapm,Lp.coeFn_neg
      (wkpGradientCLM (lowerOrderCLM (by omega : 1≤2) (Wp+H)))] with x hp0 hm0 hn hx
    have hm := hm0 hx
    rw [hGradNeg,hn,Pi.neg_apply,norm_neg] at hm
    exact le_min (hp0 hx) hm
  refine ⟨Wp,Jp,Cp,Qp,Sp,Ap,Bmatp,GQp,GSp,hWptrace,hWp,hSysp,hZerop,hCapBoth,?_⟩
  intro μ hμ hμB z R hR hRhalf hRadius hBall hχBall hOrth hLocal hLocalN T
  have hμBp : μ≤Bp := hμB.trans (min_le_left _ _)
  have hμBm : μ≤Bm := hμB.trans (min_le_right _ _)
  have hRmul : R*Cscale≤μ := (le_div_iff₀ hCscale).mp hRadius
  have hRP : R≤μ/Csp := (le_div_iff₀ hCsp).mpr
    ((mul_le_mul_of_nonneg_left hCsP hR.le).trans hRmul)
  have hRM : R≤μ/Csm := (le_div_iff₀ hCsm).mpr
    ((mul_le_mul_of_nonneg_left hCsM hR.le).trans hRmul)
  have hLocalM (i : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (z,0)) (4*R) →
        |wkpBaseCoordinateCLM (partialDerivCLM i (Wm+Hm)) x|≤Dcap*μ := by
    filter_upwards [hLocal i,hDrep i] with x hc hn hx
    rw [hn,abs_neg]
    exact hc hx
  have hLocalNM : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (z,0)) (4*R) →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (Wm+Hm)) x|≤μ := by
    filter_upwards [hLocalN,hDrep (Fin.last m)] with x hc hn hx
    rw [hn,abs_neg]
    exact hc hx
  have hpAlt := hAltp μ hμ hμBp z R hR hRhalf hRP hBall hχBall hOrth hLocal hLocalN
  have hmAlt := hAltm μ hμ hμBm z R hR hRhalf hRM hBall hχBall hOrth hLocalM hLocalNM
  rcases hpAlt with hpPos | hpUpper
  · left
    filter_upwards [hpPos] with x hx he
    have hk : κ*μ≤κp*μ := mul_le_mul_of_nonneg_right (min_le_left _ _) hμ.le
    exact (hk.trans (hx he)).trans (le_abs_self _)
  · rcases hmAlt with hmPos | hmUpper
    · left
      filter_upwards [hmPos,hDrep (Fin.last m)] with x hx hn he
      have hh := hx he
      rw [hn] at hh
      have hk : κ*μ≤κm*μ := mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le
      exact (hk.trans hh).trans (neg_le_abs _)
    · right
      filter_upwards [hpUpper,hmUpper,hDrep (Fin.last m)] with x hp0 hm0 hn he
      have hup : wkpBaseCoordinateCLM T x≤kdrop*μ := (hp0 he).trans (mul_le_mul_of_nonneg_right (le_max_left tp tm) hμ.le)
      have hm := hm0 he
      rw [hn] at hm
      have hlo : -wkpBaseCoordinateCLM T x≤kdrop*μ := hm.trans (mul_le_mul_of_nonneg_right (le_max_right tp tm) hμ.le)
      exact abs_le.mpr ⟨by linarith only [hlo],hup⟩

end WeightedCalderon.CriticalRegularity
