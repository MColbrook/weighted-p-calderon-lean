module
public import CompatibleWindowKernelJointIntegrability
public import GreenGermJointDistributionRestriction

/-! Full Schwartz/Green packaging for the SAME compatible-window patch.
The actual family may come from varying coherent source operators. There is
no global Q hypothesis. Compact cover, genuine local Green germs and proved
joint local L1 give the genuine global germ and weighted native distribution.
Both variable equations act on EVERY actual compact product test.
Codex AI; earlier actual compact-germ assembly,
kernel patch and native distribution proofs retain their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {I : Type*}
local notation "X" => Space (m + 1)

theorem actual_compatible_window_metric_green_distribution
    (T : Set X) (hT : IsOpen T) (g : MetricField (m + 1))
    (hg : SmoothMetric T g)
    (W : I → Opens X) (K : I → X × X → ℝ)
    (cover : ∀ q ∈ OffDiagonal T, ∃ i, q.1 ∈ W i ∧ q.2 ∈ W i)
    (hInside : ∀ i, (W i : Set X) ⊆ T)
    (hAgree : ∀ i j, EqOn (K i) (K j)
      (OffDiagonal ((W i : Set X) ∩ (W j : Set X))))
    (hCompactCover : ∀ A : Set X, IsCompact A → A ⊆ T →
      ∃ i, A ⊆ (W i : Set X))
    (hGerm : ∀ i, GreenGerm (W i : Set X) g (K i))
    (hJoint : ∀ i, LocallyIntegrableOn (K i)
      ((W i : Set X) ×ˢ (W i : Set X)) volume) :
    let H := compatibleWindowPatchedKernel T W K cover
    let S : Opens X := ⟨T,hT⟩
    let D := actualMetricGreenKernelDistribution S g H
    (∀ i, EqOn H (K i) (OffDiagonal (W i : Set X))) ∧
    GreenGerm T g H ∧ LocallyIntegrableOn H (T ×ˢ T) volume ∧
    Measurable H ∧ (∀ x y, H (x,y) = H (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T → H q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : X × X =>
        Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2))
        ((volume.restrict T).prod (volume.restrict T)) ∧
      D Ψ = ∫ z : X × X,
        Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2)
        ∂((volume.restrict T).prod (volume.restrict T))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict T) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume g x ∂volume.restrict T) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : X × X => chartVolume g z.1 * H z * chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (X × X))) ⊤ := by
  let H := compatibleWindowPatchedKernel T W K cover
  let S : Opens X := ⟨T,hT⟩
  have hSmooth := fun i => (hGerm i).1
  have hSym := fun i => (hGerm i).2.1
  have hEq := compatibleWindowPatchedKernel_eq_on_window
    T W K cover hInside hAgree
  have hH : GreenGerm T g H := by
    apply actual_greenGerm_of_compact_local_germs T hT g hg H
      (compatibleWindowPatchedKernel_contDiffOn T W K cover hInside hAgree hSmooth)
      (fun q hq => compatibleWindowPatchedKernel_symmetric
        T W K cover hInside hAgree hSym q.1 q.2)
    intro A hA hAT
    obtain ⟨i,hAi⟩ := hCompactCover A hA hAT
    exact ⟨W i,K i,hAi,hInside i,hGerm i,hEq i⟩
  have hPointCover : ∀ x ∈ T, ∃ i, x ∈ W i := by
    intro x hx
    obtain ⟨i,hi⟩ := hCompactCover {x} isCompact_singleton
      (by simpa only [singleton_subset_iff] using hx)
    exact ⟨i,hi (mem_singleton x)⟩
  have hL : LocallyIntegrableOn H (T ×ˢ T) volume :=
    compatibleWindowPatchedKernel_joint_locallyIntegrable
      T hT W K cover hInside hAgree hSmooth hPointCover hJoint
  refine ⟨hEq,hH,hL,
    compatibleWindowPatchedKernel_measurable T W K cover hInside hAgree hSmooth hT,
    compatibleWindowPatchedKernel_symmetric T W K cover hInside hAgree hSym,
    compatibleWindowPatchedKernel_zero_outside T W K cover,?_,?_,?_,?_,?_⟩
  · intro Ψ
    exact ⟨actualMetricGreenKernelDistribution_integrable_test S g hg H hL Ψ,
      actualMetricGreenKernelDistribution_apply S g hg H hL Ψ⟩
  · exact actualMetricGreenKernelDistribution_swap S g hg H hH hL
  · exact actualMetricGreenKernelDistribution_first_variable_point_source
      (Nat.succ_pos m) S g hg H hH hL
  · exact actualMetricGreenKernelDistribution_second_variable_point_source
      (Nat.succ_pos m) S g hg H hH hL
  · exact actualMetricGreenKernelDistribution_offDiagonal S g hg H hL

end WeightedCalderon.PhysicalExterior
