module
public import FirstLogSourceLargeDatumPhysicalGradientFloor
public import LocalContinuousPointFloorAE
import Mathlib.Tactic

/-! First-log uniform adaptation (Codex AI) of the attributed
ONE genuine AE lower collar for the ORIGINAL physical weak gradient.
Every admissible physical centre has its actual PDE-derived continuous gradient
representative and point floor. Actual overlap uniqueness and a countable cover
then construct ONE AE physical weak-gradient lower bound on the whole true
measurable collar. Representatives are never assumed equal pointwise merely
from AE identities. All weak PDE/source hypotheses and local amplitudes remain.
Codex AI; attributed true source and AE-cover proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_large_datum_normal_small_physical_AE_gradient_collar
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
    ∃ δ κ Cscale R0 Cgeo B : ℝ,
      0<δ ∧ δ<1 ∧ 0<κ ∧ 0<Cscale ∧ 0<R0 ∧ R0≤1 ∧ 1≤Cgeo ∧ 1≤B ∧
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
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈Kphys →
      let t := (A.chart aChart) x (Fin.last m)
      let R := t/(4*Cgeo)
      0<t → R≤R0 → t≤(rface/(4*B))/2 →
      dist (splitTangentialNormal ((A.chart aChart) x)).1 z<(rface/(4*B))/2 →
      κ*amp≤‖wkpGradientCLM U x‖ := by
  obtain ⟨δ,κ,Cscale,R0,Cgeo,B,D,C,a,hδ,hδ1,hκ,hCscale,hR0,hR01,
      hCgeo,hB,hD,hC,ha,ha1,hPointFloor⟩ :=
    exists_first_log_uniform_source_large_datum_normal_small_physical_gradient_floor
      A hΩb hΩne aChart hE hEi p θ hp hθ hθ1 J0 J1 hJ1 Ncap hNcap E0 hE0
      hq2 hq hθk hkk hk1 f0 hf0 Kphys Kdatum hKphys hKsource hKdatum hKt aDatum haDatum
  refine ⟨δ,κ,Cscale,R0,Cgeo,B,hδ,hδ1,hκ,hCscale,hR0,hR01,hCgeo,hB,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal ξ η hξ hξcore hηcore W hW0 hW
    H z rface amp hrface hrface1 hamp hScale hBall hNormal hComponents hLarge
  have hPoint := hPointFloor b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
    ξ η hξ hξcore hηcore W hW0 hW z rface amp hrface hrface1 hamp hScale hBall
    hNormal hComponents hLarge
  have hHeight : Continuous (fun x => (A.chart aChart) x (Fin.last m)) :=
    (EuclideanSpace.proj (Fin.last m)).continuous.comp hE.continuous
  have hRadius : Continuous (fun x => (A.chart aChart) x (Fin.last m)/(4*Cgeo)) :=
    hHeight.div_const _
  have hTangential : Continuous (fun x => (splitTangentialNormal ((A.chart aChart) x)).1) :=
    continuous_fst.comp ((tangentialNormalContinuousLinearEquiv (n := m)).continuous.comp hE.continuous)
  have hDistance : Continuous (fun x => dist (splitTangentialNormal ((A.chart aChart) x)).1 z) :=
    hTangential.dist continuous_const
  let S : Set (EuclideanSpace ℝ (Fin (m+1))) := {x | x∈Kphys ∧
    0<(A.chart aChart) x (Fin.last m) ∧
    (A.chart aChart) x (Fin.last m)/(4*Cgeo)≤R0 ∧
    (A.chart aChart) x (Fin.last m)≤(rface/(4*B))/2 ∧
    dist (splitTangentialNormal ((A.chart aChart) x)).1 z<(rface/(4*B))/2}
  have hS : MeasurableSet S :=
    hKphys.isClosed.measurableSet.inter
      ((isOpen_lt continuous_const hHeight).measurableSet.inter
        ((isClosed_le hRadius continuous_const).measurableSet.inter
          ((isClosed_le hHeight continuous_const).measurableSet.inter
            (isOpen_lt hDistance continuous_const).measurableSet)))
  have hCgeop : 0<Cgeo := lt_of_lt_of_le zero_lt_one hCgeo
  have hLocal : ∀ x∈S,∃ (r : ℝ)
      (Grad : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
      0<r ∧ Continuous Grad ∧
      Grad=ᵐ[volume.restrict (ball x r)] wkpGradientCLM U ∧ κ*amp≤‖Grad x‖ := by
    intro x hx
    obtain ⟨v,Grad,hv,hGrad,hvC,hva,hGa,hvd,hHolder,hFloor⟩ :=
      hPoint x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    refine ⟨((A.chart aChart) x (Fin.last m)/(4*Cgeo))/256,Grad,?_,hGrad,hGa,hFloor⟩
    have ht : 0<(A.chart aChart) x (Fin.last m) := hx.2.1
    positivity
  have hSfloor := ae_norm_lower_of_actual_local_continuous_point_floors
    S hS (wkpGradientCLM U) (κ*amp) hLocal
  have hFull : ∀ᵐ x ∂volume,x∈S → κ*amp≤‖wkpGradientCLM U x‖ :=
    (ae_restrict_iff' hS).mp hSfloor
  have hRestricted : ∀ᵐ x ∂volume.restrict Ω,x∈S → κ*amp≤‖wkpGradientCLM U x‖ :=
    ae_restrict_of_ae hFull
  change ∀ᵐ x ∂volume.restrict Ω,x∈Kphys → _
  filter_upwards [hRestricted] with x hx
  intro hxK
  dsimp only
  intro ht hRR0 htface hxface
  exact hx ⟨hxK,ht,hRR0,htface,hxface⟩

end WeightedCalderon.CriticalRegularity
