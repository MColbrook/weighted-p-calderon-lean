module
public import SourceLargeDatumPhysicalAEGradientCollar
public import SourceExtension
import Mathlib.Tactic

/-! ORIGINAL local smooth positive weight: actual large-datum/small-normal AE
physical UNKNOWN-gradient collar, every p>1 including p=n and both regimes.
The genuine compact logarithmic extension and all-test weak flux transfer are
constructed before all capped states. The same physical H1 state and the same
actual native graph are retained. No value, physical cap, C1/Holder or unknown
floor certificate is assumed. This remains a capped-state local collar result.
Codex AI; actual log/flux proof reused with attribution
from LocalWeightSourceFiniteAbsoluteNormalAlternative and SourceExtension. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_source_large_datum_normal_small_physical_AE_gradient_collar
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A.N)
    (hE : ContDiff ℝ ∞ (fun x => A.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A.chart aChart).symm y))
    (p θ : ℝ) (hp : 1<p) (hθ : 0<θ) (hθ1 : θ≤1)
    (γ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O) (hclO : closure Ω⊆O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x∈O,0<γ x)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ<k0) (hkk : k0<k1) (hk1 : k1<1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (Kphys Kdatum : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hKphys : IsCompact Kphys) (hKsource : Kphys⊆(A.chart aChart).source)
    (hKdatum : IsCompact Kdatum) (hKt : Kdatum⊆(A.chart aChart).target)
    (aDatum : ℝ) (haDatum : 0<aDatum) :
    ∃ b : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x∈Ω,Real.exp (b x)=γ x) ∧
    ∃ δ κ Cscale R0 Cgeo B : ℝ,
      0<δ ∧ δ<1 ∧ 0<κ ∧ 0<Cscale ∧ 0<R0 ∧ R0≤1 ∧ 1≤Cgeo ∧ 1≤B ∧
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p γ ε L U w)
          (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U w x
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
  obtain ⟨b,Vb,hb,hbc,_hsupp,_hVb,hclVb,_hVbO,heq,_hbexp,_hpos⟩ :=
    WeightedCalderon.Extension.exists_compact_log_extension (closure Ω) O
      hΩb.isCompact_closure hO hclO γ hγ hγpos
  have hWeight : ∀ x∈Ω,Real.exp (b x)=γ x :=
    fun x hx => heq x (hclVb (subset_closure hx))
  have hweight : (fun x => Real.exp (b x))=ᵐ[domainMeasure (m+1) Ω] γ := by
    filter_upwards [ae_restrict_mem A.isOpen.measurableSet] with x hx
    exact hWeight x hx
  obtain ⟨δ,κ,Cscale,R0,Cgeo,B,hδ,hδ1,hκ,hCscale,hR0,hR01,hCgeo,hB,hSource⟩ :=
    exists_actual_source_large_datum_normal_small_physical_AE_gradient_collar
      A hΩb hΩne aChart hE hEi p θ hp hθ hθ1 b hb hbc Ncap hNcap E0 hE0
      hq2 hq hθk hkk hk1 f0 hf0 Kphys Kdatum hKphys hKsource hKdatum hKt aDatum haDatum
  refine ⟨b,hb,hbc,hWeight,δ,κ,Cscale,R0,Cgeo,B,
    hδ,hδ1,hκ,hCscale,hR0,hR01,hCgeo,hB,?_⟩
  intro ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hWeakB : ∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
        (domainMeasure (m+1) Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
        ∂domainMeasure (m+1) Ω)=0 := by
    intro w
    have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w
        =ᵐ[domainMeasure (m+1) Ω] nativeCappedFluxPair p γ ε L U w := by
      filter_upwards [hweight] with x hx
      simp only [nativeCappedFluxPair,hx]
    exact ⟨(hWeak w).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hWeak w).2⟩
  exact hSource ε L hε hε1 hL U G hG htrace hWeakB hEnergy hGlobal

end WeightedCalderon.CriticalRegularity
