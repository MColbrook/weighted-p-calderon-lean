module

public import FirstLogSourceGeometricBoundaryTangentPower
public import FirstLogNativeFullNormalBoundaryClassicalPower
public import NormalTangentOperatorRange
public import SourceBoundaryLocalBallBudget
public import FirstLogActualSourceBoundaryTangentPower
public import FirstLogCappedChartUniformRepresentative
public import SourceChartC1Representative
public import FirstLogNativeBoundaryPointwiseValuePower
public import ProjectedNormalTangentGradientPower
public import ChartDatumHessianCap

/-! Actual FIRST-log uniform full-gradient boundary power in the true joint-annulus branch. SAME scalar C1 representative is constructed from the actual capped PDE. Genuine normal PDE power plus own-face tangent interpolation identify ONE full operator range. Constants before ALL smooth logs, using only J0/J1 on physical Omega; no outside log budget/Hessian or Holder/normal/tangent certificate. Both actual/reference annuli, source full-normal system and genuine core are explicit intermediate hypotheses. Attributed SourceNoncriticalBoundaryFullGradientPower; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_source_noncritical_boundary_full_gradient_power {m : ℕ}
    [Fact (0 < m+1)] {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (ic : Fin A0.N)
    (hE : ContDiff ℝ 2 (fun x => A0.chart ic x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart ic).symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ (A0.chart ic).target)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hηcore : ∀ y ∈ K, η.toFun =ᶠ[nhds y] 1)
    (p : ℝ) (hp : 1 < p)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (Ncap E0 : ℝ) (hNcap : 0 ≤ Ncap) (hE0 : 0 ≤ E0)
    (θ Nworld : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    let H := nativeChartDatumH2 (A0.chart ic) hEi f0 hf0 η
    let f := fun y => η y*f0 ((A0.chart ic).symm y)
    ∃ (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
      (ν : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ)
      (aPower : ℝ≥0) (C Cscale R0 cSmall : ℝ),
      (∀ x, Pflat x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      (∀ x, ν x = x (Fin.last m)) ∧ 0 < aPower ∧ aPower < 1 ∧ 0 < C ∧ 0 < Cscale ∧
      0 < R0 ∧ R0 ≤ 1 ∧ 0 < cSmall ∧ cSmall ≤ 1 ∧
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
      (∀ y ∈ K, ξ.toFun =ᶠ[nhds y] 1) →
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
      0 < R → R ≤ R0 → ball P (4*R) ⊆ K →
      (∀ x ∈ ball P R, χ x = 1) → Cscale*R ≤ amp →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Z := nativeH1GradientField D (W+H)
      let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        θ*μ ≤ ‖chartGradientMap (A0.chart ic) x (Z.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap (A0.chart ic) x (Z.val (baseIndex (m+1) 1) x)‖ ≤ μ ∧
        θ*μ ≤ ‖chartGradientMap (A0.chart ic) x (Zref.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap (A0.chart ic) x (Zref.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ i, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (4*R) →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp) →
      ∀ r : ℝ, 0 < r → r ≤ cSmall*R →
      ∃ d : ℝ, ∀ y ∈ ball P r ∩ HalfSpace.upper (m+1),
        ‖fderiv ℝ (fun z => v ((A0.chart ic).symm z)) y-
          (((fderiv ℝ f P).comp Pflat)+d • ν)‖ ≤
            C*amp*(r/R)^(aPower : ℝ) := by
  classical
  intro H f
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  obtain ⟨rgeom,Cgeo,Dlocal,cRoom,hrgeom,hrgeom1,hCgeo,hDlocal,hDlocal1,
      hcRoom,hcRoom1,Pflat,ν,γ,Kgrad,CscaleT,Rt,κ,Bv,hFlat,hν,hγ,hγ1,hKgrad,
      hCscaleT,hRt,hRt1,hκ,hκ1,hBv,hActual⟩ :=
    exists_first_log_uniform_capped_source_geometric_boundary_tangent_power A0 hΩb hΩne ic hE hEi
      K hK hKt f0 hf0 η hηcore p hp J0 J1 hJ1 Ncap E0 hNcap hE0 θ Nworld hθ hθ1 hq2 hq
  obtain ⟨H0,hH0,hHess⟩ := exists_actual_chart_tangent_datum_cap (A0.chart ic) hEi f0 hf0 η
  obtain ⟨an,Cn,CscaleN,han,han1,hCn,hCscaleN,hNormal⟩ :=
    exists_first_log_uniform_native_full_normal_boundary_classical_power_range hq2 hq
      (A0.chart ic) hE (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1
      p θ Nworld H0 hp hθ hθ1 hH0.le
  obtain ⟨Lf,hLf,hDatumLip⟩ := exists_smooth_compact_global_derivative_lipschitz f hf hfc
  let aPower : ℝ≥0 := min an γ
  have haPower : 0 < aPower := lt_min han hγ
  have haPower1 : aPower < 1 := lt_of_le_of_lt (min_le_left _ _) han1
  have hPan : (aPower : ℝ) ≤ an := by exact_mod_cast (min_le_left an γ)
  have hPγ : (aPower : ℝ) ≤ γ := by exact_mod_cast (min_le_right an γ)
  let Cπ : ℝ := max ‖Pflat‖ 1
  have hCπ1 : 1 ≤ Cπ := le_max_right _ _
  have hCπ : 0 < Cπ := zero_lt_one.trans_le hCπ1
  have hBvp : 0 < Bv := zero_lt_one.trans_le hBv
  let cSmall : ℝ := min (1/(16*Cπ)) (min (cRoom/16) (1/(128*Bv)))
  have hcSmall : 0 < cSmall := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcSmallπ : cSmall ≤ 1/(16*Cπ) := min_le_left _ _
  have hcSmallRoom : cSmall ≤ cRoom/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hcSmallB : cSmall ≤ 1/(128*Bv) := (min_le_right _ _).trans (min_le_right _ _)
  have hcSmall1 : cSmall ≤ 1 := hcSmallπ.trans
    ((div_le_one (by positivity : 0 < 16*Cπ)).mpr (by linarith))
  let R0 : ℝ := min rgeom Rt
  let Cscale : ℝ := max (max CscaleT CscaleN) 1
  have hCscaleT' : CscaleT ≤ Cscale := (le_max_left _ _).trans (le_max_left _ _)
  have hCscaleN' : CscaleN ≤ Cscale := (le_max_right _ _).trans (le_max_left _ _)
  have hCscale1 : 1 ≤ Cscale := le_max_right _ _
  have hCscale : 0 < Cscale := zero_lt_one.trans_le hCscale1
  let Ct : ℝ := Kgrad*8^(γ : ℝ)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  let Cd : ℝ := (Lf : ℝ)*Cπ
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  let C : ℝ := Ct+Cd*‖Pflat‖+(Ct+Cn)*‖ν‖+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨Pflat,ν,aPower,C,Cscale,R0,cSmall,hFlat,hν,haPower,haPower1,hC,hCscale,
    lt_min hrgeom hRt,(min_le_left _ _).trans hrgeom1,hcSmall,hcSmall1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  have hLog := actual_inverse_chart_first_log_budget_ae A0 ic K hKt b J0 J1 hb0 hb1
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,hTangent⟩ := hActual b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨v,Gc,hv,hGc,hva,hGa,hDv,?_⟩
  intro G hG htrace ξ ϑ χ hξ hξcore W hWzero hW J CJ Q S A B GQ GS hsys hzero
    amp μ hamp hμ hμN P R hP hR hRR0 hBall4 hχ hScale D Z Zref hband hLocal r hr hrSmall
  let vc := fun y => v ((A0.chart ic).symm y)
  let O := ball P R ∩ HalfSpace.upper (m+1)
  have hO : IsOpen O := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hPRK : ball P R ⊆ K :=
    (ball_subset_ball (by linarith : R ≤ 4*R)).trans hBall4
  have hOK : O ⊆ K := inter_subset_left.trans hPRK
  obtain ⟨hvc,hvcAE,hvcGrad,hvcFirst⟩ :=
    actual_native_chart_C1_representative_and_first_fields_on_core A0 ic hEi f0 hf0 U G hG
      htrace ξ η hξ K hKt (fun y hy => (hξcore y hy).self_of_nhds)
      (fun y hy => (hηcore y hy).self_of_nhds) W hW v hv hva O hO inter_subset_right hOK
  have hNormalCap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ amp :=
    (hLocal (Fin.last m)).mono (fun x hx he =>
      hx (ball_subset_ball (by linarith : R ≤ 4*R) he))
  have hrR : r ≤ R := hrSmall.trans (mul_le_of_le_one_left hR.le hcSmall1)
  have hScaleN : CscaleN*R ≤ amp :=
    (mul_le_mul_of_nonneg_right hCscaleN' hR.le).trans hScale
  obtain ⟨d0,hd0⟩ := hNormal b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS
    hsys hLog hzero (fun l j => hHess (Fin.last m) l j) P R hP hR hPRK hχ hScaleN
    hband hNormalCap vc hvc hvcAE r hr hrR
  refine ⟨d0,?_⟩
  intro y hy
  let t : ℝ := y (Fin.last m)
  have ht : 0 < t := hy.2
  have hPnormal : P (Fin.last m) = 0 := hP
  have hPflatP : Pflat P = P := by
    rw [hFlat P]
    have he : ((splitTangentialNormal P).1,0) = splitTangentialNormal P := by
      apply Prod.ext
      · rfl
      · exact hPnormal.symm
    rw [he]
    exact join_splitTangentialNormal P
  have htDist : t ≤ dist y P := by
    have hh := PiLp.norm_apply_le (y-P) (Fin.last m)
    have ha : |t| ≤ dist y P := by
      simpa only [t,Real.norm_eq_abs,PiLp.sub_apply,hPnormal,sub_zero,dist_eq_norm] using hh
    exact (le_abs_self t).trans ha
  have htr : t ≤ r := htDist.trans (mem_ball.mp hy.1).le
  let Py := Pflat y
  have hPyBoundary : Py ∈ HalfSpace.boundary (m+1) := by
    change Py (Fin.last m) = 0
    simp only [Py,hFlat y,joinTangentialNormal_last]
  have hPyDist : dist Py P ≤ Cπ*r := by
    calc
      _ = ‖Pflat (y-P)‖ := by rw [map_sub,hPflatP]; rfl
      _ ≤ ‖Pflat‖*‖y-P‖ := Pflat.le_opNorm _
      _ ≤ Cπ*r := mul_le_mul
        (le_max_left _ _) (by simpa only [dist_eq_norm] using (mem_ball.mp hy.1).le)
        (norm_nonneg _) hCπ.le
  have hPyRoom : dist Py P ≤ R/16 := by
    have hh := mul_le_mul_of_nonneg_left hrSmall hCπ.le
    have hc := (le_div_iff₀ (by positivity : 0 < 16*Cπ)).mp hcSmallπ
    exact hPyDist.trans (hh.trans (by nlinarith))
  let R1 : ℝ := R/8
  have hR1 : 0 < R1 := by dsimp only [R1]; positivity
  have hR1R : R1 ≤ R := by dsimp only [R1]; linarith
  have hSmall1 : ball Py R1 ⊆ ball P R := by
    intro x hx
    have hh := dist_triangle x Py P
    have hx' := mem_ball.mp hx
    apply mem_ball.mpr
    dsimp only [R1] at hx'
    linarith
  have hSmall4 : ball Py (4*R1) ⊆ ball P (4*R) := by
    intro x hx
    have hh := dist_triangle x Py P
    have hx' := mem_ball.mp hx
    apply mem_ball.mpr
    dsimp only [R1] at hx'
    linarith
  have hR1geom : R1 ≤ rgeom := hR1R.trans (hRR0.trans (min_le_left _ _))
  have hR1Rt : R1 ≤ Rt := hR1R.trans (hRR0.trans (min_le_right _ _))
  have hScaleT : CscaleT*R1 ≤ amp :=
    (mul_le_mul hCscaleT' hR1R hR1.le hCscale.le).trans hScale
  have hLocal1 (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ ball Py (4*R1) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp :=
    (hLocal i).mono (fun x hx he => hx (hSmall4 he))
  have hband1 := hband.mono (fun x hx he => hx (hSmall1 he))
  have hχ1 : ∀ x ∈ ball Py R1,χ x = 1 := fun x hx => hχ x (hSmall1 hx)
  have hyDist : dist y Py = t := by
    have he : y-Pflat y = EuclideanSpace.single (Fin.last m) t := by
      rw [hFlat y]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [t]
    rw [dist_eq_norm,he]
    simp [abs_of_pos ht]
  have hyRoom : y ∈ ball Py (cRoom*R1) := by
    apply mem_ball.mpr
    rw [hyDist]
    have hh := (mul_le_mul_of_nonneg_right hcSmallRoom hR.le)
    have htt := htr.trans (hrSmall.trans hh)
    dsimp only [R1]
    nlinarith
  have htB : 8*Bv*t ≤ R1 := by
    have hc := (le_div_iff₀ (by positivity : 0 < 128*Bv)).mp hcSmallB
    have htt := htr.trans hrSmall
    dsimp only [R1]
    nlinarith
  obtain ⟨dy,hdy,hApprox,hTan⟩ := hTangent G hG htrace ξ ϑ χ hξ hξcore
    W hWzero hW J CJ Q S A B GQ GS hsys hzero amp μ hamp hμ hμN Py R1 hPyBoundary
    hR1 hR1geom hR1Rt (hSmall4.trans hBall4) hχ1 hScaleT hband1 hLocal1
    y t hyRoom rfl ht rfl htB
  let u : ℝ := r/R
  have hu : 0 < u := div_pos hr hR
  have hu1 : u ≤ 1 := (div_le_one hR).mpr hrR
  have hup : 0 ≤ u^(aPower : ℝ) := Real.rpow_nonneg hu.le _
  have hγβ : u^(γ : ℝ) ≤ u^(aPower : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu1 hPγ
  have hanβ : u^(an : ℝ) ≤ u^(aPower : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu1 hPan
  have hRatio : (κ*t)/R1 ≤ 8*u := by
    have hκone : κ ≤ 1 := hκ1.trans (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hκone ht.le
    calc
      (κ*t)/R1 ≤ r/R1 := div_le_div_of_nonneg_right
        ((by simpa only [one_mul] using hh : κ*t ≤ t).trans htr) hR1.le
      _ = 8*u := by dsimp only [R1,u]; field_simp [hR.ne'] <;> ring
  have hpow : ((κ*t)/R1)^(γ : ℝ) ≤ 8^(γ : ℝ)*u^(aPower : ℝ) := by
    calc
      _ ≤ (8*u)^(γ : ℝ) := Real.rpow_le_rpow (by positivity) hRatio γ.coe_nonneg
      _ = 8^(γ : ℝ)*u^(γ : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hγβ (Real.rpow_nonneg (by norm_num) _)
  have hApproxβ : ‖fderiv ℝ vc y-((fderiv ℝ f Py).comp Pflat+dy • ν)‖ ≤
      Ct*amp*u^(aPower : ℝ) := by
    exact hApprox.trans ((mul_le_mul_of_nonneg_left hpow (mul_nonneg hKgrad hamp.le)).trans_eq
      (by dsimp only [Ct,vc,Py,u]; ring))
  have hNormalβ : |PDE.partialDeriv (Fin.last m) vc y-d0| ≤ Cn*amp*u^(aPower : ℝ) := by
    calc
      _ ≤ Cn*(r/R)^(an : ℝ)*amp := hd0 y hy
      _ = Cn*amp*u^(an : ℝ) := by dsimp only [u]; ring
      _ ≤ Cn*amp*u^(aPower : ℝ) :=
        mul_le_mul_of_nonneg_left hanβ (mul_nonneg hCn.le hamp.le)
  have hRAmp : R ≤ amp := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hCscale1 hR.le).trans hScale
  have hrAmp : r ≤ amp*u^(aPower : ℝ) := by
    have hrEq : r = R*u := by dsimp only [u]; field_simp
    rw [hrEq]
    exact (mul_le_mul_of_nonneg_right hRAmp hu.le).trans
      (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one hu.le hu1 (by exact_mod_cast haPower1.le)) hamp.le)
  have hDatum : ‖fderiv ℝ f Py-fderiv ℝ f P‖ ≤ Cd*amp*u^(aPower : ℝ) := by
    have hh : ‖fderiv ℝ f Py-fderiv ℝ f P‖ ≤ (Lf : ℝ)*dist Py P := by
      simpa only [dist_eq_norm] using hDatumLip.dist_le_mul Py P
    calc
      _ ≤ (Lf : ℝ)*dist Py P := hh
      _ ≤ (Lf : ℝ)*(Cπ*r) := mul_le_mul_of_nonneg_left hPyDist Lf.coe_nonneg
      _ = ((Lf : ℝ)*Cπ)*r := by ring
      _ ≤ ((Lf : ℝ)*Cπ)*(amp*u^(aPower : ℝ)) :=
        mul_le_mul_of_nonneg_left hrAmp (mul_nonneg Lf.coe_nonneg hCπ.le)
      _ = Cd*amp*u^(aPower : ℝ) := by dsimp only [Cd]; ring
  let e := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have heP : Pflat e = 0 := by
    rw [hFlat e]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e]
  have heν : ν e = 1 := by rw [hν e]; simp [e]
  have hen : ‖e‖ = 1 := by simp [e]
  have hh := norm_operator_sub_projected_affine_of_normal_and_tangent
    (fderiv ℝ vc y) (fderiv ℝ f Py) (fderiv ℝ f P) Pflat ν e heP heν dy d0
    (Ct*amp*u^(aPower : ℝ)) (Cn*amp*u^(aPower : ℝ)) (Cd*amp*u^(aPower : ℝ))
    (by positivity) (by positivity) (by positivity) hApproxβ hNormalβ hDatum
  rw [hen] at hh
  apply hh.trans
  change Ct*amp*u^(aPower : ℝ)+Cd*amp*u^(aPower : ℝ)*‖Pflat‖+
    (Ct*amp*u^(aPower : ℝ)*1+Cn*amp*u^(aPower : ℝ))*‖ν‖ ≤ C*amp*u^(aPower : ℝ)
  calc
    _ = (Ct+Cd*‖Pflat‖+(Ct+Cn)*‖ν‖)*amp*u^(aPower : ℝ) := by ring
    _ ≤ C*amp*u^(aPower : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hamp.le) hup

end WeightedCalderon.CriticalRegularity
