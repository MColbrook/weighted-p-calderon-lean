module

public import MetricFixedBallSource
public import Proof.CalderonN.FixedBallMetricEllipticity
public import Proof.CalderonN.MetricDivergence

/-! Actual metric-density source solves on the fixed ball, all positive
dimensions including two. Global metric smoothness and SPD derive the
true uniform ellipticity constants; the actual unshifted variational
solve and proved interior reconstruction produce the classical source.
The real Riemannian volume factor is retained in the literal equation.
No native inverse or smooth-source certificate is an input.
Author: Codex AI; pinned BSD-3-Clause
OpenAICalderon finite-ball/coefficient and Mathlib attribution retained. -/

@[expose] public section
noncomputable section
namespace CalderonN

open Set Filter MeasureTheory Metric
open TauCeti TauCeti.PDE
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} [NeZero n]

theorem metric_divergenceMatrix_uniformElliptic_fixedBall
    {g : MetricField n} (hg : SmoothMetric univ g) :
    ∃ lo hi : ℝ, UniformlyEllipticOn (fixedBallOpens n : Set (X n))
      (fun x i j => divergenceCoeff g x i j) lo hi := by
  have ha : ContDiff ℝ ∞ (fun x i j => divergenceCoeff g x i j : X n → Mat n) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg i j)
  exact exists_uniformEllipticOn_fixedBall _ ha.continuous
    (fun x _ => divergenceMatrix_posDef g x (hg.2 x (mem_univ _)))

theorem exists_metric_fixedBall_classical_source
    {g : MetricField n} (hg : SmoothMetric univ g)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ b : X n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      EqOn (negativeBallDivergence (fun x i j => divergenceCoeff g x i j) b)
        f (ball (0 : X n) (3/4)) ∧
      EqOn (fun x => -laplace g b x * chartVolume g x)
        f (ball (0 : X n) (3/4)) := by
  have ha : ContDiff ℝ ∞ (fun x i j => divergenceCoeff g x i j : X n → Mat n) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg i j)
  obtain ⟨lo,hi,he⟩ := metric_divergenceMatrix_uniformElliptic_fixedBall hg
  obtain ⟨b,hb,hbc,hbeq⟩ := exists_fixedBall_classical_source_unshifted ha he f hf hfc
  refine ⟨b,hb,hbc,hbeq,?_⟩
  intro x hx
  have hd : negativeBallDivergence (fun z i j => divergenceCoeff g z i j) b x =
      -laplace g b x * chartVolume g x :=
    negativeBallDivergence_eq_neg_laplace_density isOpen_univ hg hb (mem_univ _)
      (Eventually.of_forall fun _ => rfl)
  exact hd.symm.trans (hbeq hx)

end CalderonN
end
