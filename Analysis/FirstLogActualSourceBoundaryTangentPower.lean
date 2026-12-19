module

public import FirstLogCappedChartUniformRepresentative
public import FirstLogChartSourceBudgets
public import SourceChartC1Representative
public import FirstLogNativeBoundaryPointwiseValuePower
public import ProjectedNormalTangentGradientPower
public import ChartDatumHessianCap

/-! Genuine FIRST-log uniform capped-PDE boundary tangent power in the joint-annulus branch. SAME scalar is constructed by the actual weak PDE; actual own-ball Holder and normal-PDE ACL values construct the tangent approximation. Constants before all smooth logs using only J0/J1 on physical Omega. True annuli/source core/physical ball/local cap remain explicit; no C1/Holder/value certificate. Attributed ActualSourceBoundaryTangentPower, new first-log endpoints. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_source_noncritical_boundary_tangent_power {m : ℕ}
    [Fact (0 < m+1)] {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (ic : Fin A0.N)
    (hE : ContDiff ℝ 2 (fun x => A0.chart ic x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart ic).symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart ic).target)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hηK : ∀ y ∈ K, η.toFun y = 1)
    (p : ℝ) (hp : 1 < p)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (Ncap E0 : ℝ) (hNcap : 0 ≤ Ncap) (hE0 : 0 ≤ E0)
    (θ Nworld Dlocal Cgeo : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hDlocal : 0 < Dlocal) (hCgeo : 1 ≤ Cgeo)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    let H := nativeChartDatumH2 (A0.chart ic) hEi f0 hf0 η
    let f := fun y => η y*f0 ((A0.chart ic).symm y)
    ∃ (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
      (ν : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ)
      (γ : ℝ≥0) (Kgrad Cscale R0 κ Bv : ℝ),
      (∀ x, Pflat x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      (∀ x, ν x = x (Fin.last m)) ∧ 0 < γ ∧ γ < 1 ∧ 0 ≤ Kgrad ∧ 0 < Cscale ∧
      0 < R0 ∧ R0 ≤ 1 ∧ 0 < κ ∧ κ ≤ 1/4 ∧ 1 ≤ Bv ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ),ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ Ω,|b x|≤J0) → (∀ x ∈ Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn (m+1) 1 2 Ω,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) Ω) = 0) →
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω) ≤ E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω, ‖wkpGradientCLM U x‖ ≤ Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Gc : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
      ContDiffOn ℝ 1 v Ω ∧ ContinuousOn Gc Ω ∧
      v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U ∧
      Gc =ᵐ[domainMeasure (m+1) Ω] wkpGradientCLM U ∧
      (∀ x ∈ Ω, HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
      ∀ (G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ (htrace : U-G ∈ wkp0SubmoduleOn)
        (ξ ϑ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (hξ : tsupport ξ.toFun ⊆ (A0.chart ic).target),
      (∀ y ∈ K, ξ.toFun y = 1) →
      ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      lowerOrderCLM (by omega : 1≤2) W =
        (localizedHalfSpacePullbackCLM A0.isOpen.measurableSet
          (A0.chart_contDiff ic) (A0.chart_symm_contDiff ic) (A0.chart_target_bounded ic)
          (A0.chart_mem_iff_upper ic) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn (A0.chart ic) p ε L b K ϑ W H J CJ Q S A B GQ GS →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), χ x = 1 → nativeFluxOwnLoad Q x = 0) →
      ∀ amp μ : ℝ, 0 < amp → 0 < μ → μ ≤ Nworld →
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ), P ∈ HalfSpace.boundary (m+1) →
      0 < R → ball P R ⊆ K → (∀ x ∈ ball P R, χ x = 1) → Cscale*R ≤ amp →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Z := nativeH1GradientField D (W+H)
      let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        θ*μ ≤ ‖chartGradientMap (A0.chart ic) x (Z.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap (A0.chart ic) x (Z.val (baseIndex (m+1) 1) x)‖ ≤ μ ∧
        θ*μ ≤ ‖chartGradientMap (A0.chart ic) x (Zref.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap (A0.chart ic) x (Zref.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ amp) →
      ∀ (y : EuclideanSpace ℝ (Fin (m+1))) (t : ℝ),
      y ∈ K → y (Fin.last m) = t → 0 < t → Pflat y = P → 8*Bv*t ≤ R →
      t/(4*Cgeo) ≤ R0 →
      closedBall ((A0.chart ic).symm y) (t/(4*Cgeo)) ⊆ Ω →
      (∀ᵐ x ∂domainMeasure (m+1) (ball ((A0.chart ic).symm y) (t/(4*Cgeo))),
        ‖wkpGradientCLM U x‖ ≤ Dlocal*amp) →
      ∃ d : ℝ, |d| ≤ amp ∧
        ‖fderiv ℝ (fun z => v ((A0.chart ic).symm z)) y-
          (((fderiv ℝ f (Pflat y)).comp Pflat)+d • ν)‖ ≤
            Kgrad*amp*((κ*t)/R)^(γ : ℝ) ∧
        ∀ e : EuclideanSpace ℝ (Fin (m+1)), Pflat e = e → ν e = 0 →
          ‖fderiv ℝ (fun z => v ((A0.chart ic).symm z)) y e-
            fderiv ℝ f (Pflat y) e‖ ≤ Kgrad*amp*((κ*t)/R)^(γ : ℝ)*‖e‖ := by
  classical
  intro H f
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  obtain ⟨H0,hH0,hHess⟩ := exists_actual_chart_tangent_datum_cap (A0.chart ic) hEi f0 hf0 η
  obtain ⟨Pflat,ν,κ0,ab,Cscale,Bv,hFlat,hν,hκ0,hκ01,hab,hab1,hCscale,hBv,hPoint⟩ :=
    exists_first_log_uniform_native_normal_boundary_pointwise_value_power hq2 hq
      (A0.chart ic) hE (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1
      p θ Nworld H0 hp hθ hθ1 hH0.le
  obtain ⟨R0,ηc,Cc,ai,hR0,hR01,hηc,hηc1,hCc,hai,hai1,hGlobal⟩ :=
    exists_first_log_uniform_capped_global_C1_chart_holder_representative A0.isOpen hΩb hΩne
      (fun y => (A0.chart ic).symm y) hEi K hK p (1/4) hp (by norm_num) (by norm_num)
      J0 J1 hJ1 Ncap hNcap E0 hE0 hq2 hq
      (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  have hCg : 0 < Cgeo := lt_of_lt_of_le zero_lt_one hCgeo
  let κ : ℝ := min κ0 (ηc/(8*Cgeo))
  have hκ : 0 < κ := lt_min hκ0 (by positivity)
  have hκκ0 : κ ≤ κ0 := min_le_left _ _
  have hκsmall : κ ≤ ηc/(8*Cgeo) := min_le_right _ _
  obtain ⟨Cv,hCv,hValues⟩ := hPoint κ hκ hκκ0
  let Ch : ℝ := (Cc : ℝ)*Dlocal
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
  obtain ⟨γ,Kg,hγ,hγ1,hKg,hInterp⟩ :=
    exists_projected_normal_tangent_gradient_power_bound f hf hfc Pflat ν Ch Cv Cscale
      hCh hCv.le hCscale ai ab hai hai1 hab hab1
  refine ⟨Pflat,ν,γ,Kg,Cscale,R0,κ,Bv,hFlat,hν,hγ,hγ1,hKg,hCscale,
    hR0,hR01,hκ,hκκ0.trans hκ01,hBv,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  have hLog := actual_inverse_chart_first_log_budget_ae A0 ic K hKt b J0 J1 hb0 hb1
  obtain ⟨v,Gc,hv,hGc,hvC,hva,hGa,hDv,hGcap,hChart⟩ :=
    hGlobal b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨v,Gc,hvC,hGc,hva,hGa,hDv,?_⟩
  intro G hG htrace ξ ϑ χ hξ hξK W hWzero hW J CJ Q S A B GQ GS hsys hzero
    amp μ hamp hμ hμN P R hP hR hRK hχ hScale D Z Zref hband hNormal
    y t hyK hy ht hPy htR hRphys hClosed hLocal
  let O := ball P R ∩ HalfSpace.upper (m+1)
  have hO : IsOpen O := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hOK : O ⊆ K := inter_subset_left.trans hRK
  obtain ⟨hvc,hvcAE,hvcGrad,hvcFirst⟩ :=
    actual_native_chart_C1_representative_and_first_fields_on_core A0 ic hEi f0 hf0 U G
      hG htrace ξ η hξ K hKt hξK hηK W hW v hvC hva O hO inter_subset_right hOK
  let vc := fun z => v ((A0.chart ic).symm z)
  obtain ⟨d,hd,hValue⟩ := hValues b hb amp μ ε L hamp hμ hμN hε hL
    ϑ χ W H J CJ Q S A B GQ GS hsys hLog hzero (fun l j => hHess (Fin.last m) l j)
    hWzero f hf hfc (nativeChartDatumH2_base_ae (A0.chart ic) hEi f0 hf0 η)
    P R hP hR hRK hχ hScale hband hNormal y t hy ht hPy htR vc hvc.continuousOn hvcAE
  let ρ : ℝ := t/(4*Cgeo)
  let s : ℝ := κ*t
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsηρ : s ≤ ηc*ρ := by
    have hκ4 : κ ≤ ηc/(4*Cgeo) :=
      hκsmall.trans (div_le_div_of_nonneg_left hηc.le
        (by positivity : 0 < 4*Cgeo) (by nlinarith : 4*Cgeo ≤ 8*Cgeo))
    have hh := mul_le_mul_of_nonneg_right hκ4 ht.le
    exact hh.trans_eq (by dsimp only [ρ]; ring)
  have hsρ : s ≤ ρ := hsηρ.trans (mul_le_of_le_one_left hρ.le hηc1)
  have hsR : s ≤ R := by
    have hκ1 : κ ≤ 1 := (hκκ0.trans hκ01).trans (by norm_num)
    have hst : s ≤ t := mul_le_of_le_one_left ht.le hκ1
    have htR' : t ≤ R := by
      have hBvt := mul_le_mul_of_nonneg_right hBv ht.le
      nlinarith
    exact hst.trans htR'
  obtain ⟨hDiff,hHolder⟩ := hChart y ρ hyK hρ hRphys hClosed
    (Dlocal*amp) (mul_pos hDlocal hamp) hLocal
  have hSmall : ball y s ⊆ ball y (ηc*ρ) := ball_subset_ball hsηρ
  have hNormHolder : HolderOnWith ⟨Ch*amp/s^(ai : ℝ),by positivity⟩ ai
      (fderiv ℝ vc) (ball y s) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx z hz
    have hh : ‖fderiv ℝ vc x-fderiv ℝ vc z‖ ≤
        (Real.toNNReal ((Cc : ℝ)*(Dlocal*amp)/ρ^(ai : ℝ)) : ℝ)*dist x z^(ai : ℝ) := by
      simpa only [dist_eq_norm,vc,Function.comp_def] using hHolder.dist_le (hSmall hx) (hSmall hz)
    apply hh.trans
    have hn : 0 ≤ (Cc : ℝ)*(Dlocal*amp)/ρ^(ai : ℝ) := by positivity
    rw [Real.coe_toNNReal _ hn]
    apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    change (Cc : ℝ)*(Dlocal*amp)/ρ^(ai : ℝ) ≤ Ch*amp/s^(ai : ℝ)
    rw [show (Cc : ℝ)*(Dlocal*amp) = Ch*amp by dsimp only [Ch]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hs _)
      (Real.rpow_le_rpow hs.le hsρ ai.coe_nonneg)
  obtain ⟨hGrad,hTang⟩ := hInterp vc d y s R amp hs hsR hamp hScale
    (fun x hx => hDiff x (hSmall hx)) hNormHolder hValue
  exact ⟨d,hd,hGrad,hTang⟩

end WeightedCalderon.CriticalRegularity
