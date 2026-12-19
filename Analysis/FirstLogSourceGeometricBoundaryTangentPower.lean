module

public import SourceBoundaryLocalBallBudget
public import FirstLogActualSourceBoundaryTangentPower
public import FirstLogCappedChartUniformRepresentative
public import SourceChartC1Representative
public import FirstLogNativeBoundaryPointwiseValuePower
public import ProjectedNormalTangentGradientPower
public import ChartDatumHessianCap

/-! Source geometry discharges the true physical interior-ball/local-gradient-cap inputs of the FIRST-log uniform tangent estimate. Constants before all logs with only J0/J1 on true Omega; actual joint annuli/normal PDE remain explicit. Attributed SourceGeometricBoundaryTangentPower and actual local ball/cap transport; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_source_geometric_boundary_tangent_power {m : ℕ}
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
    ∃ rgeom Cgeo Dlocal cRoom : ℝ,
      0 < rgeom ∧ rgeom ≤ 1 ∧ 1 ≤ Cgeo ∧ 0 < Dlocal ∧ 1 ≤ Dlocal ∧
      0 < cRoom ∧ cRoom ≤ 1 ∧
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
      0 < R → R ≤ rgeom → R ≤ R0 → ball P (4*R) ⊆ K →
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
      ∀ (y : EuclideanSpace ℝ (Fin (m+1))) (t : ℝ),
      y ∈ ball P (cRoom*R) → y (Fin.last m) = t → 0 < t →
      Pflat y = P → 8*Bv*t ≤ R →
      ∃ d : ℝ, |d| ≤ amp ∧
        ‖fderiv ℝ (fun z => v ((A0.chart ic).symm z)) y-
          (((fderiv ℝ f (Pflat y)).comp Pflat)+d • ν)‖ ≤
            Kgrad*amp*((κ*t)/R)^(γ : ℝ) ∧
        ∀ e : EuclideanSpace ℝ (Fin (m+1)), Pflat e = e → ν e = 0 →
          ‖fderiv ℝ (fun z => v ((A0.chart ic).symm z)) y e-
            fderiv ℝ f (Pflat y) e‖ ≤ Kgrad*amp*((κ*t)/R)^(γ : ℝ)*‖e‖ := by
  classical
  intro H f
  obtain ⟨rgeom,Cgeo,Dlocal,cRoom,hrgeom,hrgeom1,hCgeo,hDlocal,hDlocal1,
      hcRoom,hcRoom1,hGeometry⟩ :=
    exists_actual_source_boundary_local_ball_and_cap_budget A0 ic K hK hKt
  have hηK : ∀ y ∈ K, η.toFun y = 1 := fun y hy => (hηcore y hy).self_of_nhds
  obtain ⟨Pflat,ν,γ,Kgrad,Cscale,R0,κ,Bv,hFlat,hν,hγ,hγ1,hKgrad,hCscale,
      hR0,hR01,hκ,hκ1,hBv,hActual⟩ :=
    exists_first_log_uniform_capped_source_noncritical_boundary_tangent_power A0 hΩb hΩne ic hE hEi
      K hK hKt f0 hf0 η hηK p hp J0 J1 hJ1 Ncap E0 hNcap hE0
      θ Nworld Dlocal Cgeo hθ hθ1 hDlocal hCgeo hq2 hq
  refine ⟨rgeom,Cgeo,Dlocal,cRoom,hrgeom,hrgeom1,hCgeo,hDlocal,hDlocal1,
    hcRoom,hcRoom1,Pflat,ν,γ,Kgrad,Cscale,R0,κ,Bv,hFlat,hν,hγ,hγ1,hKgrad,
    hCscale,hR0,hR01,hκ,hκ1,hBv,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,hTangent⟩ := hActual b hb hbc hb0 hb1 ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨v,Gc,hv,hGc,hva,hGa,hDv,?_⟩
  intro G hG htrace ξ ϑ χ hξ hξcore W hWzero hW J CJ Q S A B GQ GS hsys hzero
    amp μ hamp hμ hμN P R hP hR hRgeom hRR0 hBall4 hχ hScale D Z Zref hband hLocal
    y t hyBall hyt ht hPy htR
  have hPRK : ball P R ⊆ K :=
    (ball_subset_ball (by linarith : R ≤ 4*R)).trans hBall4
  have hyK : y ∈ K :=
    hBall4 (ball_subset_ball (by nlinarith : cRoom*R ≤ 4*R) hyBall)
  let z := (splitTangentialNormal P).1
  have hPnormal : P (Fin.last m) = 0 := hP
  have hPjoin : joinTangentialNormal (z,0) = P := by
    have he : (z,0) = splitTangentialNormal P := by
      apply Prod.ext
      · rfl
      · exact hPnormal.symm
    rw [he]
    exact join_splitTangentialNormal P
  obtain ⟨hClosed,hLocalPhys⟩ := hGeometry hΩb hEi f0 hf0 U G hG htrace ξ η hξ
    hξcore hηcore W hW amp hamp.le z R hR hRgeom
    (by simpa only [hPjoin] using hBall4)
    (by simpa only [hPjoin] using hLocal) y
    (by simpa only [hPjoin] using hyBall) (by simpa only [hyt] using ht)
  have hNormal : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ amp :=
    (hLocal (Fin.last m)).mono (fun x hx he =>
      hx (ball_subset_ball (by linarith : R ≤ 4*R) he))
  have hCg : 0 < Cgeo := zero_lt_one.trans_le hCgeo
  have htR' : t ≤ R := by nlinarith
  have hPhysR : t/(4*Cgeo) ≤ R0 :=
    (div_le_self ht.le (by linarith : 1 ≤ 4*Cgeo)).trans (htR'.trans hRR0)
  exact hTangent G hG htrace ξ ϑ χ hξ
    (fun y hy => (hξcore y hy).self_of_nhds)
    W hWzero hW J CJ Q S A B GQ GS hsys hzero amp μ hamp hμ hμN
    P R hP hR hPRK hχ hScale hband hNormal y t hyK hyt ht hPy htR hPhysR
    (by simpa only [hyt] using hClosed) (by simpa only [hyt] using hLocalPhys)

end WeightedCalderon.CriticalRegularity
