module

public import FirstLogSourceTangentialUpperDrop
public import CappedWeakSignSymmetry
public import NativeChartDatumSign

/-! First-log uniform adaptation by Codex AI of the attributed
genuine SAME-source TWO-SIGN tangential strict amplitude drop. The actual negative weak state/trace/global gradient cap and native H2 pullback identity are derived, not assumed; H2 weak-graph injectivity identifies the negative chart state with the negative of the SAME positive state. Genuine datum/gradient representative signs and the two source upper-drop callers yield ONE actual absolute component drop, without initial small-set or H2/row/test/energy certificates. Local physical/component amplitude and small smooth tangential face datum remain explicit; this is not the complementary large-datum or full closure theorem. Codex AI, reuse attributed genuine source/sign/native graph calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open Metric SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_actual_weighted_source_absolute_tangential_upper_drop {m : ℕ} [Fact (0 < m+1)]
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
          |PDE.partialDeriv l f (joinTangentialNormal (y,0))| ≤ a0*μ) →
        let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
          ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
        let Pfield := nativeH1GradientField Dom (W+H)
        let T := partialDerivCLM l (W+H);
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
          ‖chartGradientMap (A0.chart a) x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
          |wkpBaseCoordinateCLM T x| ≤ Hamp*μ) →
        ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (R/2) →
          |wkpBaseCoordinateCLM T x| ≤ kdrop*μ := by
  intro f H
  let f0m := fun x => -f0 x
  have hf0m : ContDiff ℝ ∞ f0m := hf0.neg
  let fm := fun y => η y*f0m ((A0.chart a).symm y)
  let Hm := nativeChartDatumH2 (A0.chart a) hEi f0m hf0m η
  obtain ⟨δp,kp,hδp,hakp,hkp,hPlus⟩ :=
    exists_first_log_uniform_actual_weighted_source_tangential_upper_drop A0 hΩb a hE hEi p hp f0 hf0 J0 J1 hJ1
      N hN ξ η χ θ hξtarget hξbound K V hK hKt hV hKV hχK hξcore hηcore hθcore
      hq2 hqtop hq a0 Hamp ha0 ha0H
  obtain ⟨δm,km,hδm,hakm,hkm,hMinus⟩ :=
    exists_first_log_uniform_actual_weighted_source_tangential_upper_drop A0 hΩb a hE hEi p hp f0m hf0m J0 J1 hJ1
      N hN ξ η χ θ hξtarget hξbound K V hK hKt hV hKV hχK hξcore hηcore hθcore
      hq2 hqtop hq a0 Hamp ha0 ha0H
  have hHneg : Hm= -H := nativeChartDatumH2_neg (A0.chart a) hEi f0 hf0 η
  have hfm : fm= -f := by
    funext y
    change η y*(-f0 ((A0.chart a).symm y))= -(η y*f0 ((A0.chart a).symm y))
    ring
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hdf (l : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) :
      PDE.partialDeriv l fm x= -PDE.partialDeriv l f x := by
    have hd : fderiv ℝ fm x= -fderiv ℝ f x := by
      rw [hfm]
      exact ((hf.differentiable (by simp) x).hasFDerivAt.neg).fderiv
    change fderiv ℝ fm x (EuclideanSpace.single l 1)=
      -(fderiv ℝ f x (EuclideanSpace.single l 1))
    rw [hd]
    rfl
  refine ⟨min δp δm,max kp km,lt_min hδp hδm,
    hakp.trans (le_max_left _ _),max_lt hkp hkm,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  obtain ⟨Wp,hWptrace,hWp,hDropP⟩ := hPlus b hb hbc hb0 hb1 ε L hε hL U G hG htrace hweak hcap
  have hGm := native_datum_base_neg_ae G f0 hG
  have htracem := native_affine_trace_neg U G htrace
  have hweakm := native_capped_weak_equation_neg p (fun x => Real.exp (b x)) ε L U hweak
  have hcapm := native_gradient_cap_neg U N hcap
  obtain ⟨Wm,hWmtrace,hWm,hDropM⟩ :=
    hMinus b hb hbc hb0 hb1 ε L hε hL (-U) (-G) hGm htracem hweakm hcapm
  have hInput :
      (⟨(-U)-(-G),htracem⟩ : H10SpaceOn (m+1) Ω)=
        -(⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) := by
    apply Subtype.ext
    change (-U)-(-G)= -(U-G)
    abel
  have hWlow : lowerOrderCLM (by omega : 1 ≤ 2) Wm=
      -(lowerOrderCLM (by omega : 1 ≤ 2) Wp) := by
    rw [hWm,hWp,hInput,map_neg]
    rfl
  have hWneg : Wm= -Wp := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    simpa only [map_neg] using hWlow
  have hZneg : Wm+Hm= -(Wp+H) := by rw [hWneg,hHneg];module
  have hGradNeg : wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (Wm+Hm))=
      -(wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (Wp+H))) := by
    simp only [hZneg,map_neg]
  have hDrep (i : Fin (m+1)) :
      (wkpBaseCoordinateCLM (partialDerivCLM i (Wm+Hm)) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => -wkpBaseCoordinateCLM (partialDerivCLM i (Wp+H)) x := by
    rw [hZneg,map_neg,map_neg]
    exact Lp.coeFn_neg _
  refine ⟨Wp,hWptrace,hWp,?_⟩
  intro μ hμ hμN l hl z hz R hR hRδ hBall hχball hdatum Dom Pfield T hupper hTupper
  have hupperM : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
      ‖chartGradientMap (A0.chart a) x
        ((nativeH1GradientField Dom (Wm+Hm)).val (baseIndex (m+1) 1) x)‖ ≤ μ := by
    have hFneg : nativeH1GradientField Dom (Wm+Hm)= -Pfield := by
      change nativeH1GradientField Dom (Wm+Hm)= -(nativeH1GradientField Dom (Wp+H))
      rw [hZneg]
      unfold nativeH1GradientField
      simp only [map_neg]
      simpa only [Pi.neg_apply] using!
        (map_neg (VectorValued.ofComponentsCLM (n := m+1) (m := m+1) (k := 1) (p := 2)
          (Ω := Dom))
          (fun i : Fin (m+1) => partialDerivCLM i (Wp+H)))
    filter_upwards [hupper,Lp.coeFn_neg (Pfield.val (baseIndex (m+1) 1))]
      with x hx hn hy
    rw [hFneg]
    change ‖chartGradientMap (A0.chart a) x
      ((-(Pfield.val (baseIndex (m+1) 1))) x)‖ ≤ μ
    rw [hn,Pi.neg_apply,map_neg,norm_neg]
    exact hx hy
  have hupperTM : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
      wkpBaseCoordinateCLM (partialDerivCLM l (Wm+Hm)) x ≤ Hamp*μ := by
    filter_upwards [hTupper,hDrep l] with x hx hn hy
    rw [hn]
    exact (neg_le_abs _).trans (hx hy)
  have hpDrop := hDropP μ hμ hμN l hl z hz R hR
    (hRδ.trans (min_le_left _ _)) hBall hχball
    (fun y hy => (le_abs_self _).trans (hdatum y hy)) hupper
    (hTupper.mono (fun x hx hy => (le_abs_self _).trans (hx hy)))
  have hmDrop := hDropM μ hμ hμN l hl z hz R hR
    (hRδ.trans (min_le_right _ _)) hBall hχball
    (fun y hy => by rw [hdf];exact (neg_le_abs _).trans (hdatum y hy))
    hupperM hupperTM
  filter_upwards [hpDrop,hmDrop,hDrep l] with x hp0 hm0 hn hy
  have hup : wkpBaseCoordinateCLM T x ≤ max kp km*μ :=
    (hp0 hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
  have hlo : -wkpBaseCoordinateCLM T x ≤ max kp km*μ := by
    have hh := hm0 hy
    rw [hn] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le)
  exact abs_le.mpr ⟨by linarith only [hlo],hup⟩

end WeightedCalderon.CriticalRegularity
