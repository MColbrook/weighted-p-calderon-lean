module

public import SourceSmallDatumAllComponentAlternative
public import LocalWeightSourceSmallDatumAllComponentAlternative

/-! Stronger actual source range form of the small-center boundary alternative.
In addition to the source-only SAME-state collar/every-component drop, it
EXPOSES the actual K-gradient cap by the returned Bamp, already derived in
the normal source constructor. Thus the starting maximum-component amplitude
is genuinely bounded by the same displayed budget. At every small radius
the source scale is small OR a normal collar holds OR EVERY component drops.
The compact log extension, genuine all-H10 source/H2/Piola, sqrt(n), actual
datum window and matching chart graph are constructed. The proof reuses
the preceding actual source construction with attribution while retaining its
additional proved range fact, without changing its accepted proof bytes.
Fixed aligned chart/global N/local coordinate caps/small center datum remain;
large-center datum, original boundary C1-alpha and ambient extension remain open.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_small_datum_bounded_scale_alternative {m : ℕ} [Fact (0 < m+1)]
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
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) (W+H)) x‖ ≤ Bamp) ∧
        ∀ μ : ℝ,0 < μ → μ ≤ Bamp →
        ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0 < R → R ≤ r0 →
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
        (μ ≤ Cscale*R) ∨
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            κ*μ ≤ |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|) ∨
        (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∈ ball (joinTangentialNormal (z,0)) (R/2) →
            |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ kdrop*μ) := by
  classical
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
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  obtain ⟨D0,H0,Bamp,κ,tn,δn,Cn,hD0,hH0,hBamp,hκ,hκtn,htn,hδn,hCn,
      hHcap,hHess,hNormal⟩ :=
    exists_weighted_source_absolute_normal_alternative hq2 hqtop hq
      A0 hΩb a hE hEi p hp b f0 hb hbc hf0 N hN ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore
  obtain ⟨c,hc,hc1,hPhys⟩ := exists_actual_chart_physical_cap_of_component_caps
    (A0.chart a) (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt
  obtain ⟨Cf,hCf,hDatum⟩ := exists_actual_smooth_datum_component_difference_budget f hf K hK
  let δtan : ℝ := min δn (1/8)
  have hδtan : 0 < δtan := lt_min hδn (by norm_num)
  have hδnle : δtan ≤ δn := min_le_left _ _
  have hδsmall : δtan ≤ 1/8 := min_le_right _ _
  let a0 : ℝ := 2*δtan/c
  let Hamp : ℝ := 1/c
  have ha0 : 0 < a0 := by dsimp only [a0];positivity
  have ha0H : a0 < Hamp := by
    dsimp only [a0,Hamp]
    apply (div_lt_div_iff_of_pos_right hc).mpr
    linarith only [hδsmall]
  let Nt : ℝ := N+c*Bamp+1
  have hNNt : N ≤ Nt := by
    dsimp only [Nt]
    linarith only [mul_nonneg hc.le hBamp.le]
  have hNt : 0 ≤ Nt := hN.trans hNNt
  obtain ⟨δt,kt,hδt,hakt,hkt,hTang⟩ :=
    exists_actual_weighted_source_absolute_tangential_upper_drop A0 hΩb a
      (hE.of_le (by simp)) hEi p hp b f0 hb hbc hf0 Nt hNt ξ η χ θ hξtarget hξbound
      K V hK hKt hV hKV hχK hξcore hηcore hθcore hq2 hqtop hq a0 Hamp ha0 ha0H
  let kdrop : ℝ := max tn (c*kt)
  have hκdrop : κ < kdrop := hκtn.trans_le (le_max_left _ _)
  have hckt : c*kt < 1 := by
    have hh := mul_lt_mul_of_pos_left hkt hc
    have he : c*Hamp=1 := by dsimp only [Hamp];field_simp [hc.ne']
    simpa only [he] using hh
  have hkdrop : kdrop < 1 := max_lt htn hckt
  let Cscale : ℝ := Cn+2*Cf/δtan+1
  have hCscale : 0 < Cscale := by dsimp only [Cscale];positivity
  have hCnle : Cn ≤ Cscale := by
    have hh : 0 ≤ 2*Cf/δtan := by positivity
    dsimp only [Cscale]
    linarith only [hh]
  have hCfdiv : 2*Cf/δtan ≤ Cscale := by dsimp only [Cscale];linarith only [hCn]
  let r0 : ℝ := min δt (1/2)
  have hr0 : 0 < r0 := lt_min hδt (by norm_num)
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

  obtain ⟨W,J,CJ,Q,S,A,Bmat,GQ,GS,hWtrace,hWbase,hsys,hzero,hCap,hAlt⟩ :=
    hNormal ε L hε hL U G hG htrace hweakB hcap
  have hcapNt := hcap.mono (fun x hx => hx.trans hNNt)
  obtain ⟨Wt,hWttrace,hWtbase,hTangDrop⟩ := hTang ε L hε hL U G hG htrace hweakB hcapNt
  have hWsame : Wt=W := by
    apply native_H2_lowerOrder_injective (HalfSpace.isOpen_upper (m+1))
    exact hWtbase.trans hWbase.symm
  rw [hWsame] at hTangDrop
  refine ⟨W,hWtrace,hWbase,hCap,?_⟩
  intro μ hμ hμB z R hR hRr0 hBall hχBall hOrth hSmall hLocal
  by_cases hBad : μ ≤ Cscale*R
  · exact Or.inl hBad
  right
  have hRadius : R ≤ μ/Cscale := (le_div_iff₀ hCscale).mpr (by
    have hh : Cscale*R < μ := lt_of_not_ge hBad
    nlinarith only [hh])
  let P := joinTangentialNormal (z,0)
  have hP : P ∈ HalfSpace.boundary (m+1) := by
    change P (Fin.last m)=0
    exact joinTangentialNormal_last (z,0)
  have hPK : P ∈ K := hBall (mem_ball_self (by positivity : 0 < 2*R))
  have hRhalf : R ≤ 1/2 := hRr0.trans (min_le_right _ _)
  have hRt : R ≤ δt := hRr0.trans (min_le_left _ _)
  have hRmul : R*Cscale ≤ μ := (le_div_iff₀ hCscale).mp hRadius
  have hRnormal : R ≤ μ/Cn := (le_div_iff₀ hCn).mpr
    ((mul_le_mul_of_nonneg_left hCnle hR.le).trans hRmul)
  have hSmallNormal : ‖smoothTangentDatumField f (Fin.last m) P‖ ≤ δn*μ :=
    hSmall.trans (mul_le_mul_of_nonneg_right hδnle hμ.le)
  have hNormalAlt := hAlt μ hμ hμB z R hR hRhalf hRnormal hBall hχBall hOrth hSmallNormal hLocal
  rcases hNormalAlt with hCollar | hNormalDrop
  · exact Or.inl hCollar
  right
  intro i
  by_cases hi : i=Fin.last m
  · subst i
    filter_upwards [hNormalDrop] with x hx hy
    exact (hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left tn (c*kt)) hμ.le)
  have hμc : 0 < c*μ := mul_pos hc hμ
  have hμNt : c*μ ≤ Nt+1 := by
    have hh := mul_le_mul_of_nonneg_left hμB hc.le
    dsimp only [Nt]
    linarith only [hh,hN]
  have hCfR : Cf*(2*R) ≤ δtan*μ := by
    have hh := (mul_le_mul_of_nonneg_left hCfdiv hR.le).trans hRmul
    have hh' : (2*Cf*R)/δtan ≤ μ := by convert! hh using 1 <;> ring
    have hm := (div_le_iff₀ hδtan).mp hh'
    nlinarith only [hm]
  have hFace : ∀ y : EuclideanSpace ℝ (Fin m),
      joinTangentialNormal (y,0) ∈ ball P (2*R) →
      |PDE.partialDeriv i f (joinTangentialNormal (y,0))| ≤ a0*(c*μ) := by
    intro y hy
    have hcenter : |PDE.partialDeriv i f P| ≤ δtan*μ := by
      have hh := PiLp.norm_apply_le (smoothTangentDatumField f (Fin.last m) P) i
      have he : ‖smoothTangentDatumField f (Fin.last m) P i‖=|PDE.partialDeriv i f P| := by
        simp only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hi,Real.norm_eq_abs]
      rw [he] at hh
      exact hh.trans hSmall
    have hyR : dist (joinTangentialNormal (y,0)) P ≤ 2*R := (mem_ball.mp hy).le
    have hdiff := hDatum P hPK i (joinTangentialNormal (y,0))
      (hyR.trans (by linarith only [hRhalf]))
    have hnum := mul_le_mul_of_nonneg_left hyR hCf.le
    have heq : 2*δtan*μ=a0*(c*μ) := by
      dsimp only [a0]
      field_simp [hc.ne']
      <;> ring
    calc
      _ = |(PDE.partialDeriv i f (joinTangentialNormal (y,0))-PDE.partialDeriv i f P)+
          PDE.partialDeriv i f P| := by congr 1;ring
      _ ≤ |PDE.partialDeriv i f (joinTangentialNormal (y,0))-PDE.partialDeriv i f P|+
          |PDE.partialDeriv i f P| := abs_add_le _ _
      _ ≤ Cf*dist (joinTangentialNormal (y,0)) P+δtan*μ := add_le_add hdiff hcenter
      _ ≤ Cf*(2*R)+δtan*μ := by linarith only [hnum]
      _ ≤ 2*δtan*μ := by nlinarith only [hCfR]
      _ = _ := heq
  let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  have hPhysical := hPhys Dom (W+H) (ball P (2*R)) hBall μ hμ.le hLocal
  have hComponent : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
      |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ Hamp*(c*μ) := by
    have he : Hamp*(c*μ)=μ := by
      dsimp only [Hamp]
      field_simp [hc.ne']
    rw [he]
    exact hLocal i
  have hDrop := hTangDrop (c*μ) hμc hμNt i hi P hP R hR hRt hBall hχBall hFace hPhysical hComponent
  filter_upwards [hDrop] with x hx hy
  have hh : |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ (c*kt)*μ := by
    convert! hx hy using 1 <;> ring
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right tn (c*kt)) hμ.le)

end WeightedCalderon.CriticalRegularity
