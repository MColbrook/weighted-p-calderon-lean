module
public import UniformOriginalWeightClosedDomainScalarExtension
public import CompactCoefficientGradientBounds
public import WeakRepresentativeTransport
public import ActualGradientHolderDual
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! A compact family of the ACTUAL coefficient value and first-gradient closure
readings constructs ONE common original-p scalar/gradient Holder family.
Actual weak existence and AE representative transport give real solutions and
their true trace, with no solution-map/equicontinuity certificate. The compact
hypothesis is only on these first-jet readings; a literal C1alpha norm-topology
bridge is supplied separately. Codex AI; reuse the
attributed first-log PDE/uncapping, compact extrema, weak existence and Mathlib
Riesz isometry/modulus proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_uniform_scalar_solution_on_compact_coefficient_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x,SmoothPositiveWeight D.carrier (γ x))
    (hcoef : Continuous (fun x => smoothWeightClosureMap D (γ x) (hγ x)))
    (G : X → C(closure (D.carrier : Set (Space n)),Space n))
    (hG : Continuous G)
    (hGrep : ∀ x (y : closure (D.carrier : Set (Space n))),G x y=gradient (γ x) y)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ a A B M : ℝ≥0,0<a ∧ a<1 ∧
      ∃ F : K → Space n → ℝ,
        ∀ x,ContDiff ℝ 1 (F x) ∧ HasCompactSupport (F x) ∧
          HolderWith A a (fderiv ℝ (F x)) ∧
          (∀ y,‖fderiv ℝ (F x) y‖≤B) ∧
          (∀ y∈closure (D.carrier : Set (Space n)),‖F x y‖≤M) ∧
          EqOn (F x) f0 (frontier (D.carrier : Set (Space n))) ∧
          IsWeakSolution D.carrier p (γ x) (F x) (gradient (F x)) ∧
          SameTrace D.carrier p (F x) f0 (gradient (F x)) (gradient f0) ∧
          ∀ (u : Space n → ℝ) (g : Space n → Space n),
            IsWeakSolution D.carrier p (γ x) u g →
            SameTrace D.carrier p u f0 g (gradient f0) →
            F x=ᵐ[domainMeasure D.carrier]u ∧
            gradient (F x)=ᵐ[domainMeasure D.carrier]g := by
  classical
  obtain ⟨c,C,N,hc,hC,hN,hBudgets⟩ :=
    exists_uniform_weight_gradient_budgets_on_compact_family
      D K hK γ hγ hcoef G hG hGrep
  obtain ⟨a,A,B,M,ha,ha1,hFamily⟩ :=
    exists_uniform_original_weight_closed_domain_scalar_C1_holder_extension
      D hn p hp f0 hf0 c C N hc hC hN
  have hEx (x : K) := hFamily (γ x) (hγ x) (by
    intro y hy
    have hb := hBudgets x x.property y (subset_closure hy)
    exact ⟨hb.1,hb.2.1,hb.2.2.1⟩)
  choose F hFC hFc hFH hFB hFM hF0 hAny using hEx
  have hfMem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space n)) (subset_univ _) f0 hf0.contDiffOn
  refine ⟨a,A,B,M,ha,ha1,F,?_⟩
  intro x
  obtain ⟨u,g,hu,ht⟩ := exists_weakDirichlet_of_smoothWeight
    D hn p hp (γ x) (hγ x) f0 (gradient f0) hfMem
  obtain ⟨hValue,hGrad⟩ := hAny x u g hu ht
  exact ⟨hFC x,hFc x,hFH x,hFB x,hFM x,hF0 x,
    original_weak_solution_congr_ae hValue.symm hGrad.symm hu,
    original_sameTrace_congr_ae hValue.symm hGrad.symm ht,hAny x⟩

theorem actual_gradient_holder_of_fderiv_holder
    {n : ℕ} (u : Space n → ℝ) (A a : ℝ≥0)
    (hH : HolderWith A a (fderiv ℝ u)) :
    HolderWith A a (gradient u) := by
  apply holderOnWith_univ.mp
  apply actual_holderOnWith_of_norm_distance_bound
  intro x _ y _
  have he : ‖gradient u x-gradient u y‖=‖fderiv ℝ u x-fderiv ℝ u y‖ := by
    change ‖(InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ u x)-
      (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ u y)‖=_
    rw [←map_sub,(InnerProductSpace.toDual ℝ (Space n)).symm.norm_map]
  rw [he]
  simpa only [dist_eq_norm] using hH.dist_le x y

theorem actual_holder_family_equicontinuous
    {I Y E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace E]
    (A a : ℝ≥0) (ha : 0<a) (F : I → Y → E)
    (hF : ∀ i,HolderWith A a (F i)) : Equicontinuous F := by
  have haR : 0<(a : ℝ) := ha
  have hMod : Tendsto (fun t : ℝ => (A : ℝ)*t^(a : ℝ)) (𝓝 0) (𝓝 0) := by
    have hCont : Continuous (fun t : ℝ => (A : ℝ)*t^(a : ℝ)) :=
      (continuous_const : Continuous (fun _ : ℝ => (A : ℝ))).mul
        (Real.continuous_rpow_const a.coe_nonneg)
    simpa only [Real.zero_rpow haR.ne',mul_zero] using hCont.tendsto (0 : ℝ)
  exact (Metric.uniformEquicontinuous_of_continuity_modulus
    (fun t : ℝ => (A : ℝ)*t^(a : ℝ)) hMod F
    (fun x y i => (hF i).dist_le x y)).equicontinuous

end WeightedCalderon.CriticalRegularity
