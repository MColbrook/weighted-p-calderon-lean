module
public import ActualSmoothDomainPrescribedGradientHolderTransport
public import CompactTensorEllipticity
public import GeometricBoundary
import Mathlib.Tactic
/-! The smooth SPD original model constructs every original-domain coefficient
budget needed by the interior gradient theorem. Compact C1 bounds and genuine
compact SPD positivity are used; no Holder/entry/ellipticity certificate is input.
Attributed compact calculus and pinned compact positivity reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric SobolevSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_coefficient_holder_budgets
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (γ : ℝ≥0) (hγ : γ≤1) :
    ∃ (α Λ : ℝ) (C : ℝ≥0),0<α ∧ 0≤Λ ∧
      (∀ i j,HolderOnWith C γ (fun x => g x i j) (D.carrier : Set (Space (m+1)))) ∧
      (∀ x∈(D.carrier : Set (Space (m+1))),∀ i j,‖g x i j‖≤Λ) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),∀ ξ : Fin (m+1) → ℝ,
        α*∑ i,ξ i*ξ i≤∑ i,∑ j,g x i j*ξ j*ξ i := by
  classical
  letI : NeZero (m+1) := ⟨by omega⟩
  obtain ⟨R,hR,hRoom⟩ := D.bounded.subset_ball_lt 0 (0 : Space (m+1))
  have hClosedRoom : (D.carrier : Set (Space (m+1)))⊆closedBall 0 R :=
    hRoom.trans ball_subset_closedBall
  have hBudget : ∀ i j,∃ C M : ℝ≥0,
      HolderOnWith C γ (fun x => g x i j) (closedBall (0 : Space (m+1)) R) ∧
      ∀ x∈closedBall (0 : Space (m+1)) R,‖g x i j‖≤(M : ℝ) :=
    fun i j => exists_actual_holder_bound_of_compact_convex_C1
      (closedBall 0 R) (isCompact_closedBall 0 R) (convex_closedBall 0 R)
      (fun x => g x i j)
      ((contDiffOn_univ.mp (hg.1 i j)).of_le (by simp)).contDiffOn γ hγ
  choose HC HM hHC hHM using hBudget
  let C : ℝ≥0 := ∑ i,∑ j,HC i j
  let Λ : ℝ := ((∑ i,∑ j,HM i j : ℝ≥0) : ℝ)
  have hHCle (i j : Fin (m+1)) : HC i j≤C := by
    apply le_trans (Finset.single_le_sum (f := fun k : Fin (m+1) => HC i k)
      (fun k _ => show 0≤HC i k from zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k : Fin (m+1) => ∑ l,HC k l)
      (fun k _ => show 0≤(∑ l,HC k l : ℝ≥0) from zero_le) (Finset.mem_univ i)
  have hHMle (i j : Fin (m+1)) : (HM i j : ℝ)≤Λ := by
    have hh : HM i j≤∑ k,∑ l,HM k l := by
      apply le_trans (Finset.single_le_sum (f := fun k : Fin (m+1) => HM i k)
        (fun k _ => show 0≤HM i k from zero_le) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun k : Fin (m+1) => ∑ l,HM k l)
        (fun k _ => show 0≤(∑ l,HM k l : ℝ≥0) from zero_le) (Finset.mem_univ i)
    exact_mod_cast hh
  obtain ⟨α,hα,hLower⟩ :=
    ConductivityMetric.exists_uniform_lower_of_global_smoothSPD_on_compact
      (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure g hg
  refine ⟨α,Λ,C,hα,NNReal.coe_nonneg _,
    fun i j => ((hHC i j).mono hClosedRoom).mono_const (hHCle i j),
    fun x hx i j => (hHM i j x (hClosedRoom hx)).trans (hHMle i j),?_⟩
  intro x hx ξ
  have hh := hLower x (subset_closure hx) ξ
  change α*(∑ i,ξ i*ξ i)≤principalEnergy (g x) ξ at hh
  convert hh using 1
  unfold principalEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end WeightedCalderon.CriticalRegularity
