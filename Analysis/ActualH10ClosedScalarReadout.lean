module
public import ActualH10ZeroExtensionGradient
public import ActualSmoothDomainExteriorDensity
public import ActualNativeClosedScalarJet
public import PDE.Analysis.Normed.PiLp.CompareExp
import Mathlib.Tactic
/-! ONE actual continuous scalar on the entire closed domain, with
literal zero frontier values, is constructed from a native H10 state
and bounded actual weak gradient. Genuine zero extension and the proved
bounded-gradient representative on one large ball replace pointwise
claims about Lp classes. Smooth-chart exterior density forces zero
values at EVERY frontier point. Mathlib/PDEAtlas/project proof reuse
is attributed in the parents. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_H10_closed_zero_scalar_of_gradient_bound
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Boundary.C1ExtensionAtlas n Ω) (U : H10SpaceOn n Ω)
    (N : ℝ) (hN : 0≤N)
    (hCap : ∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM (U : H1SpaceOn n Ω) x‖≤N) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ≥0),
      Continuous v ∧ HolderOnWith C 1 v (closure Ω) ∧
      (∀ x∈frontier Ω,v x=0) ∧
      v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (U : H1SpaceOn n Ω) := by
  classical
  let W : H1SpaceOn n univ := ZeroTrace.zeroExtendH10 A.isOpen.measurableSet U
  have hCapVolume : ∀ᵐ x ∂volume,x∈Ω →
      ‖wkpGradientCLM (U : H1SpaceOn n Ω) x‖≤N :=
    (ae_restrict_iff' A.isOpen.measurableSet).mp hCap
  have hWCapVolume : ∀ᵐ x ∂volume,‖wkpGradientCLM W x‖≤N := by
    filter_upwards [actual_H10_zeroExtension_gradient_ae A.isOpen.measurableSet U,
      hCapVolume] with x hw hx
    rw [hw]
    by_cases hxΩ : x∈Ω
    · rw [Set.indicator_of_mem hxΩ]
      exact hx hxΩ
    · rw [Set.indicator_of_notMem hxΩ,norm_zero]
      exact hN
  have hWCap : ∀ᵐ x ∂domainMeasure n univ,‖wkpGradientCLM W x‖≤N := by
    simpa only [domainMeasure,Measure.restrict_univ] using! hWCapVolume
  obtain ⟨ρ,hρ⟩ := A.bounded.isCompact_closure.isBounded.subset_ball
    (0 : EuclideanSpace ℝ (Fin n))
  let s : ℝ := |ρ|+1
  have hs : 0<s := by dsimp only [s]; positivity
  have hClSmall : closure Ω⊆ball (0 : EuclideanSpace ℝ (Fin n)) s := by
    intro x hx
    have hd : dist x 0<ρ := hρ hx
    have hr : ρ≤|ρ| := le_abs_self ρ
    change dist x 0<s
    dsimp only [s]
    linarith only [hd,hr]
  have hClBig : closure Ω⊆ball (0 : EuclideanSpace ℝ (Fin n)) (2*s) :=
    hClSmall.trans (ball_subset_ball (by linarith only [hs] : s≤2*s))
  obtain ⟨v,C,hv,hHolder,hAE⟩ :=
    exists_lipschitz_representative_of_bounded_native_gradient
      isOpen_univ W N hN hWCap (0 : EuclideanSpace ℝ (Fin n)) (64*s)
      (by positivity) (subset_univ _)
  have hScale : (64*s)/32=2*s := by ring
  rw [hScale] at hHolder hAE
  have hAEVolume : ∀ᵐ x ∂volume,x∈ball (0 : EuclideanSpace ℝ (Fin n)) (2*s) →
      v x=wkpBaseCoordinateCLM W x :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mp hAE
  have hBase : (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] Ω.indicator (fun x => wkpBaseCoordinateCLM (U : H1SpaceOn n Ω) x) := by
    simpa only [W,wkpBaseCoordinateCLM_apply] using!
      ZeroTrace.zeroExtendH10_coordinate_apply_ae A.isOpen.measurableSet U (baseIndex n 1)
  have hRead : v =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (U : H1SpaceOn n Ω) := by
    filter_upwards [ae_restrict_of_ae hAEVolume,ae_restrict_of_ae hBase,
      ae_restrict_mem A.isOpen.measurableSet] with x hx hb hxΩ
    exact (hx (hClBig (subset_closure hxΩ))).trans
      (hb.trans (Set.indicator_of_mem hxΩ _))
  let Eout : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) (2*s)∩(closure Ω)ᶜ
  have hEout : IsOpen Eout := isOpen_ball.inter isClosed_closure.isOpen_compl
  have hZeroAE : v =ᵐ[volume.restrict Eout] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_of_ae hAEVolume,ae_restrict_of_ae hBase,
      ae_restrict_mem hEout.measurableSet] with x hx hb hxE
    exact (hx hxE.1).trans (hb.trans
      (Set.indicator_of_notMem (fun h => hxE.2 (subset_closure h)) _))
  have hZero := MeasureTheory.Measure.eqOn_open_of_ae_eq hZeroAE hEout
    hv.continuousOn continuousOn_const
  have hZeroClosed := hZero.closure hv continuous_const
  refine ⟨v,C,hv,hHolder.mono hClBig,?_,hRead⟩
  intro x hx
  apply hZeroClosed
  have hc : x∈closure ((closure Ω)ᶜ) :=
    actual_C1_domain_frontier_subset_closure_exterior A hx
  exact isOpen_ball.inter_closure ⟨hClBig (frontier_subset_closure hx),hc⟩

end WeightedCalderon.CriticalRegularity
