module
public import NormalLogUniformCoefficientBounds
public import PlanarLogCoefficientResidual
import Mathlib.Tactic

/-! Actual coordinate derivatives and uniformly bounded regularized logarithmic
residual for the true normal coefficient family. The common Taylor constant is
derived by the preceding normal geometry theorem. This is a local parametrix
calculation, not yet a Green comparison or an across-pole distribution law.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem normalLogCoefficientFamily_partial_sub_identity
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap)
    (q z : X n) (hpos : 0 < (normalLogMetricFamily g e expMap (q,z)).det)
    (k i j : I n) :
    PDE.partialDeriv k
      (fun w => normalLogCoefficientFamily g e expMap (q,w) i j - (if i = j then 1 else 0)) z =
      (fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,z)) (0,axis k) := by
  have hf := contDiffOn_normalLogCoefficientFamily g hg e he expMap hExp i j
  have hdiff := (hf.contDiffAt
    ((isOpen_normalLogMetricFamily_positive g hg e he expMap hExp).mem_nhds hpos)).differentiableAt
      (by simp)
  have hin : HasFDerivAt (fun w : X n => (q,w))
      (ContinuousLinearMap.inr ℝ (X n) (X n)) z := by
    have hid : (ContinuousLinearMap.inr ℝ (X n) (X n)) =
        (0 : X n →L[ℝ] X n).prod (ContinuousLinearMap.id ℝ (X n)) := by
      ext w <;> rfl
    rw [hid]
    simpa only [Function.id_def] using!
      (hasFDerivAt_const q z).prodMk (hasFDerivAt_id z)
  have hc := (hdiff.hasFDerivAt.comp z hin).sub_const (if i = j then (1 : ℝ) else 0)
  change (fderiv ℝ
    (fun w => normalLogCoefficientFamily g e expMap (q,w) i j - (if i = j then 1 else 0)) z) (axis k) = _
  simpa only [Function.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using congrArg (fun D => D (axis k)) hc.fderiv

theorem exists_planar_normalLog_regularized_residual_bound
    {Y Ω : Set (X 2)} (hΩ : IsOpen Ω) {L : ℝ} {g : MetricField 2}
    (hgE : Elliptic Ω L g) (hL : 0 < L)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame 2) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    {expMap : X 2 × X 2 → X 2} (hExp : ContDiff ℝ ∞ expMap)
    {R : X 2 → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (K : Set (X 2)) (hK : IsCompact K) (hKY : K ⊆ Y) (hKΩ : K ⊆ Ω)
    (hframe : ∀ q ∈ K, ∀ i j, metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      K ×ˢ Metric.closedBall (0 : X 2) r ⊆
        {p | 0 < (normalLogMetricFamily g e expMap p).det} ∧
      ∀ q ∈ K, ∀ z ∈ Metric.closedBall (0 : X 2) r, ∀ eps : ℝ, eps ≠ 0 →
        |planarRegularizedCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g e expMap (q,w) i j -
            (if i = j then 1 else 0)) eps z| ≤ C := by
  obtain ⟨r,B,hr,hB,hTube,hBounds⟩ :=
    exists_normalLogCoefficientFamily_uniform_taylor hΩ hgE hL hg e he hExp hN K hK hKY hKΩ hframe
  refine ⟨r,16 * B / (2 * Real.pi),hr,by positivity,hTube,?_⟩
  intro q hq z hz eps heps
  apply planar_regularized_coefficient_residual_bound _ eps heps z B hB
  · intro i j
    exact (hBounds q hq z hz i j).1
  · intro i j
    rw [normalLogCoefficientFamily_partial_sub_identity g hg e he expMap hExp q z
      (hTube ⟨hq,hz⟩) i i j]
    simpa only [norm_axis,mul_one] using (hBounds q hq z hz i j).2 (axis i)

end WeightedCalderon.DistributionRegularity
