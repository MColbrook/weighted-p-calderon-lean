module
public import OriginalFrontierScalarExtension
public import ClosedDomainScalarAssembly
public import OriginalInteriorHolder
public import ActualGradientHolderDual
public import WeakDirichletExistence

/-! GENUINE original weighted C1/Holder regularity on the ENTIRE CLOSED DOMAIN.
Source-only smooth bounded D, n>=2, every real p>1, actual smooth positive
original gamma and smooth datum construct ONE compact GLOBAL C1 SCALAR whose
ACTUAL Frechet derivative is globally Holder with a positive exponent. Its
values and actual classical gradient represent EVERY original weak Dirichlet
solution, and its value equals the prescribed datum on the ENTIRE frontier.
The scalar collar is genuinely uncapped and identified with the SAME original
solution; original interior PDE regularity and a constructed finite scalar
partition complete the entire closed-domain assembly. No atlas, cap, regularity,
jet, scalar extension, convergence or family-equicontinuity certificate is
supplied. Coefficient-family uniformity and boundary noncritical infinity
bootstrap remain separate. Codex AI; attributed actual source/limit/interior,
Mathlib compactness and genuine scalar partition proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_original_weight_actual_closed_domain_scalar_C1_holder_extension
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ (F : Space n → ℝ) (a A M N : ℝ≥0),
      0 < a ∧ a < 1 ∧ ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith A a (fderiv ℝ F) ∧
      (∀ x,‖F x‖ ≤ M) ∧ (∀ x,‖fderiv ℝ F x‖ ≤ N) ∧
      EqOn F f0 (frontier (D.carrier : Set (Space n))) ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ u g →
        SameTrace D.carrier p u f0 g (gradient f0) →
        F =ᵐ[volume.restrict (D.carrier : Set (Space n))] u ∧
        gradient F =ᵐ[volume.restrict (D.carrier : Set (Space n))] g := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨V,a,A,B,F,hV,hFrontier,ha,ha1,hFC,hFc,hFH,hFB,hF0,hAny⟩ :=
    exists_original_weight_whole_frontier_actual_scalar_C1_holder_extension
      D hn p hp γ hγ f0 hf0
  have hfMem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space n)) (subset_univ _) f0 hf0.contDiffOn
  obtain ⟨u0,g0,hu0,ht0⟩ := exists_weakDirichlet_of_smoothWeight
    D hn p hp γ hγ f0 (gradient f0) hfMem
  obtain ⟨v,hv,hvGrad,hva,hGa,hDv,hInterior⟩ :=
    original_weak_solution_has_actual_local_C1_holder_gradient
      D hn p hp γ hγ f0 hf0 u0 g0 hu0 ht0
  have hFv : EqOn F v ((D.carrier : Set (Space n)) ∩ V) :=
    Measure.eqOn_open_of_ae_eq
      ((hAny u0 g0 hu0 ht0).trans
        (hva.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).symm)
      (D.carrier.isOpen.inter hV) hFC.continuous.continuousOn
      (hv.continuousOn.mono inter_subset_left)
  have hLocal : ∀ P ∈ (D.carrier : Set (Space n)),
      ∃ (r : ℝ) (C b : ℝ≥0),
        0 < r ∧ closedBall P r ⊆ (D.carrier : Set (Space n)) ∧
        0 < b ∧ b < 1 ∧ ContDiffOn ℝ 1 v (ball P r) ∧
        HolderOnWith C b (fderiv ℝ v) (ball P r) := by
    intro P hP
    obtain ⟨s,hs,hBall⟩ := Metric.isOpen_iff.mp D.carrier.isOpen P hP
    have hClosed : closedBall P (s/2) ⊆ (D.carrier : Set (Space n)) := by
      intro x hx
      apply hBall
      have hd : dist x P ≤ s/2 := hx
      change dist x P < s
      linarith only [hd,hs]
    obtain ⟨r,C,b,hr,hrs,hb,hb1,hH⟩ :=
      hInterior P (s/2) (by positivity) hClosed
    have hRoom : closedBall P r ⊆ (D.carrier : Set (Space n)) :=
      (closedBall_subset_closedBall hrs).trans hClosed
    refine ⟨r,C,b,hr,hRoom,hb,hb1,
      hv.mono (ball_subset_closedBall.trans hRoom),?_⟩
    exact actual_holderOn_fderiv_of_holder_gradient v (ball P r) C b hH
  obtain ⟨G,b,C,N,hb,hb1,hGC,hGc,hGH,hGN,hGv,hG0⟩ :=
    exists_actual_whole_closed_domain_scalar_C1_holder_extension
      (D.carrier : Set (Space n)) D.carrier.isOpen D.bounded
      v f0 F V hV hFrontier a A B ha ha1 hFC hFH hFB hFv hF0 hLocal
  have hGGrad : EqOn (gradient G) (gradient v) (D.carrier : Set (Space n)) := by
    intro x hx
    have hGerm : G =ᶠ[𝓝 x] v := by
      filter_upwards [D.carrier.isOpen.mem_nhds hx] with y hy
      exact hGv hy
    change (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ G x) =
      (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ v x)
    rw [hGerm.fderiv_eq]
  have hGAE : G =ᵐ[volume.restrict (D.carrier : Set (Space n))] u0 := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet,hva] with x hx he
    exact (hGv hx).trans he
  have hGradAE : gradient G =ᵐ[volume.restrict (D.carrier : Set (Space n))] g0 := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet,hGa] with x hx he
    exact (hGGrad hx).trans he
  obtain ⟨M0,hM0⟩ := hGc.exists_bound_of_continuous hGC.continuous
  let M : ℝ≥0 := ⟨max M0 0,le_max_right _ _⟩
  have hM : ∀ x,‖G x‖ ≤ M := by
    intro x
    change ‖G x‖ ≤ max M0 0
    exact (hM0 x).trans (le_max_left _ _)
  refine ⟨G,b,C,M,N,hb,hb1,hGC,hGc,hGH,hM,hGN,hG0,?_⟩
  intro u g hu ht
  have hUnique := weakDirichlet_unique_of_smoothWeight D hn hγ hu0 hu
    (sameTrace_of_same_extension hp hu0.2.1 hu.2.1 hfMem ht0 ht)
  exact ⟨hGAE.trans hUnique.1,hGradAE.trans hUnique.2⟩

end WeightedCalderon.CriticalRegularity
