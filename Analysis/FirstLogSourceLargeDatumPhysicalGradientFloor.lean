module
public import SourcePhysicalAffineValueGeometry
public import SourcePhysicalProjectedDatumFloor
public import SourcePhysicalLocalGradientCap
public import FirstLogCappedAffineGradientFloor
import Mathlib.Tactic

/-! First-log uniform adaptation (Codex AI) of the attributed
actual UNKNOWN physical gradient floor in the large-datum / small-normal branch.
The SAME actual native graph gives genuine original-base affine values and a
genuine LOCAL physical gradient cap. Its actual projected DATUM derivative floor
is derived at each OWN projected point. The actual capped PDE constructs C1 and
Holder representatives and turns those values into the unknown derivative floor.
No C1, Holder, affine-value, physical-cap or unknown-gradient-floor certificate
is supplied. All constants precede epsilon/L, every weak state, face ball and
physical centre. Codex AI, composing the attributed
Root PDE interior/interpolation proofs with the true source/chart constructions. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_large_datum_normal_small_physical_gradient_floor
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A.N)
    (hE : ContDiff ℝ ∞ (fun x => A.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart aChart).symm y))
    (p θ : ℝ) (hp : 1<p) (hθ : 0<θ) (hθ1 : θ≤1)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ<k0) (hkk : k0<k1) (hk1 : k1<1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (Kphys Kdatum : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆(A.chart aChart).source)
    (hKdatum : IsCompact Kdatum) (hKt : Kdatum⊆(A.chart aChart).target)
    (aDatum : ℝ) (haDatum : 0<aDatum) :
    ∃ (δ κ Cscale R0 Cgeo B D : ℝ) (C a : ℝ≥0),
      0<δ ∧ δ<1 ∧ 0<κ ∧ 0<Cscale ∧ 0<R0 ∧ R0≤1 ∧
      1≤Cgeo ∧ 1≤B ∧ 1≤D ∧ 0<C ∧ 0<a ∧ a<1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
          ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
      (hξ : tsupport ξ.toFun⊆(A.chart aChart).target),
      (∀ y∈Kdatum,ξ.toFun=ᶠ[nhds y] 1) →
      (∀ y∈Kdatum,η.toFun=ᶠ[nhds y] 1) →
      ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff aChart) (A.chart_symm_contDiff aChart)
          (A.chart_target_bounded aChart) (A.chart_mem_iff_upper aChart)
          ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
          WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
      let H := nativeChartDatumH2 (A.chart aChart) hEi f0 hf0 η
      ∀ (z : EuclideanSpace ℝ (Fin m)) (rface amp : ℝ),
      0<rface → rface≤1 → 0<amp → Cscale*rface≤amp →
      ball (joinTangentialNormal (z,0)) rface⊆Kdatum →
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball (joinTangentialNormal (z,0)) rface →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) y|≤δ*amp) →
      (∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball (joinTangentialNormal (z,0)) rface →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) y|≤amp) →
      aDatum*amp≤‖smoothTangentDatumField
        (fun y => η y*f0 ((A.chart aChart).symm y)) (Fin.last m)
        (joinTangentialNormal (z,0))‖ →
      ∀ x∈Kphys,
      let t := (A.chart aChart) x (Fin.last m)
      let R := t/(4*Cgeo)
      0<t → R≤R0 → t≤(rface/(4*B))/2 →
      dist (splitTangentialNormal ((A.chart aChart) x)).1 z<(rface/(4*B))/2 →
      ∃ (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Grad : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
      Continuous v ∧ Continuous Grad ∧ ContDiffOn ℝ 1 v (ball x (R/256)) ∧
      v=ᵐ[volume.restrict (ball x (R/256))] wkpBaseCoordinateCLM U ∧
      Grad=ᵐ[volume.restrict (ball x (R/256))] wkpGradientCLM U ∧
      (∀ y∈ball x (R/256),HasFDerivAt v (innerSL ℝ (Grad y)) y) ∧
      HolderOnWith (Real.toNNReal ((C : ℝ)*(D*amp)/R^(a : ℝ))) a
        (fderiv ℝ v) (ball x (R/2048)) ∧ κ*amp≤‖Grad x‖ := by
  obtain ⟨D,hD,hD1,hPhysicalCap⟩ :=
    exists_actual_source_physical_local_gradient_cap A aChart Kdatum hKdatum hKt
  obtain ⟨aPhysical,Cdatum,haPhysical,hCdatum,hDatumFloor⟩ :=
    exists_actual_source_physical_projected_datum_derivative_floor
      (A.chart aChart) hE hEi f0 hf0 Kphys Kdatum hKphys hKsource hKdatum aDatum haDatum
  have haPDE : 0<aPhysical/D := div_pos haPhysical hD
  obtain ⟨Rpde,C,a,ηpde,hRpde,hRpde1,hC,ha,ha1,hηpde,hPDEFloor⟩ :=
    exists_first_log_uniform_capped_affine_gradient_floor A.isOpen hΩb hΩne
      p J0 J1 hp hJ1 Ncap hNcap E0 hE0 hq2 hq
      (aPhysical/D) haPDE
  obtain ⟨F,V,hF,hFc,hV,hKphysV,hGerm,δ,Caff,rgeom,Cgeo,B,
      hδ,hδ1,hCaff,hrgeom,hCgeo,hB,hAffine⟩ :=
    exists_actual_source_physical_affine_value_and_geometry_bound
      A aChart hE hEi f0 hf0 Kphys hKphys hKsource (ηpde*D) (mul_pos hηpde hD)
  let Cscale : ℝ := max Caff Cdatum
  let R0 : ℝ := min Rpde rgeom
  let κ : ℝ := aPhysical/2
  have hCscale : 0<Cscale := hCaff.trans_le (le_max_left _ _)
  have hR0 : 0<R0 := lt_min hRpde hrgeom
  have hR01 : R0≤1 := (min_le_left _ _).trans hRpde1
  refine ⟨δ,κ,Cscale,R0,Cgeo,B,D,C,a,
    hδ,hδ1,(by dsimp [κ];positivity),hCscale,hR0,hR01,hCgeo,hB,hD1,hC,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal ξ η hξ hξcore hηcore W hW0 hW
    H z rface amp hrface hrface1 hamp hScale hBall hNormal hComponents hLarge
    x hx t R ht hRR0 htface hxface
  have hCgeop : 0<Cgeo := lt_of_lt_of_le zero_lt_one hCgeo
  have hBp : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hR : 0<R := by dsimp [R];positivity
  have hρface : rface/(4*B)≤rface :=
    div_le_self hrface.le (by linarith)
  have htRface : t≤rface := htface.trans ((half_le_self (by positivity)).trans hρface)
  have hRface : R≤rface :=
    (div_le_self ht.le (by linarith : 1≤4*Cgeo)).trans htRface
  have hScaleAff : Caff*rface≤amp :=
    (mul_le_mul_of_nonneg_right (le_max_left Caff Cdatum) hrface.le).trans hScale
  have hRAff : R≤amp/Caff :=
    hRface.trans ((le_div_iff₀ hCaff).mpr (by nlinarith only [hScaleAff]))
  have hRgeom : R≤rgeom := hRR0.trans (min_le_right _ _)
  obtain ⟨hBallΩ,hBallChart,hValue⟩ :=
    hAffine U G hG htrace ξ η hξ Kdatum hKt
      (fun y hy => (hξcore y hy).self_of_nhds)
      (fun y hy => (hηcore y hy).self_of_nhds)
      W hW0 hW z rface amp hrface hamp hBall hNormal
      x hx ht hRgeom hRAff htface hxface
  have hCapPhysical := hPhysicalCap hΩb hEi f0 hf0 U G hG htrace ξ η hξ hξcore hηcore
    W hW (ball (joinTangentialNormal (z,0)) rface) hBall amp hamp.le hComponents
  have hCapFull : ∀ᵐ y ∂volume,y∈Ω → y∈(A.chart aChart).source →
      (A.chart aChart) y∈ball (joinTangentialNormal (z,0)) rface →
      ‖wkpGradientCLM U y‖≤D*amp := by
    apply (ae_restrict_iff' A.isOpen.measurableSet).mp
    simpa only [domainMeasure] using hCapPhysical
  have hLocal : ∀ᵐ y ∂domainMeasure (m+1) (ball x R),‖wkpGradientCLM U y‖≤D*amp := by
    change ∀ᵐ y ∂volume.restrict (ball x R),‖wkpGradientCLM U y‖≤D*amp
    filter_upwards [ae_restrict_of_ae hCapFull,ae_restrict_mem isOpen_ball.measurableSet]
      with y hy hyBall
    have hyR := ball_subset_closedBall hyBall
    exact hy (hBallΩ hyR) (hBallChart y hyR).1 (hBallChart y hyR).2
  have hP : joinTangentialNormal (z,0)∈Kdatum :=
    hBall (mem_ball_self hrface)
  have hDatumScale : Cdatum*rface≤amp :=
    (mul_le_mul_of_nonneg_right (le_max_right Caff Cdatum) hrface.le).trans hScale
  have hNear : dist (splitTangentialNormal ((A.chart aChart) x)).1 z≤rface :=
    hxface.le.trans ((half_le_self (by positivity)).trans hρface)
  have hDatumActual := hDatumFloor η amp hamp z rface hP hrface hrface1 hDatumScale
    (hηcore _ hP) hLarge x hx hNear F (hGerm x (hKphysV hx))
  have hDatumPDE : (aPhysical/D)*(D*amp)≤‖fderiv ℝ F x‖ := by
    calc
      _ = aPhysical*amp := by field_simp [hD.ne'] <;> ring
      _ ≤ _ := hDatumActual
  have hValuePDE : ∀ᵐ y ∂volume.restrict (ball x (R/2048)),
      ‖wkpBaseCoordinateCLM U y-F x-fderiv ℝ F x (y-x)‖≤ηpde*(D*amp)*R := by
    filter_upwards [hValue] with y hy
    exact hy.trans_eq (by ring)
  obtain ⟨v,Grad,hv,hGrad,hvC,hva,hGa,hvd,hHolder,hFloor⟩ :=
    hPDEFloor b hb hbc hb0 hb1 ε L hε hε1 hL U hWeak hEnergy hGlobal x R hR
      (hRR0.trans (min_le_left _ _)) hBallΩ (D*amp) (mul_pos hD hamp) hLocal
      (fderiv ℝ F x) (F x) hValuePDE hDatumPDE
  refine ⟨v,Grad,hv,hGrad,hvC,hva,hGa,hvd,hHolder,?_⟩
  calc
    κ*amp = (aPhysical/D/2)*(D*amp) := by dsimp [κ];field_simp [hD.ne'] <;> ring
    _ ≤ ‖Grad x‖ := hFloor

end WeightedCalderon.CriticalRegularity
