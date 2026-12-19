module
public import NormalLogMetricFamily
import Mathlib.Tactic

/-! Actual symmetry of the framed normal metric and density-weighted inverse.
These identities follow from the genuine positive background metric and literal
Jacobian pullback; no operator symmetry certificate is assumed.
New assembly: Codex AI; OpenAICalderon BSD-3-Clause and
Mathlib Apache-2.0 matrix identities are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem normalLogMetricFamily_entry_symm
    (g : MetricField n) (hg : ∀ x,(g x).PosDef)
    (e : Frame n) (expMap : X n × X n → X n) (q z : X n) (i j : I n) :
    normalLogMetricFamily g e expMap (q,z) i j =
      normalLogMetricFamily g e expMap (q,z) j i := by
  unfold normalLogMetricFamily framedNormalMetric normalPullbackMetricPair
  simp only [one_smul]
  exact metricPair_comm
    (hg (expMap (q,frameVector e q z))) _ _

theorem normalLogMetricFamily_transpose
    (g : MetricField n) (hg : ∀ x,(g x).PosDef)
    (e : Frame n) (expMap : X n × X n → X n) (q z : X n) :
    (normalLogMetricFamily g e expMap (q,z)).transpose =
      normalLogMetricFamily g e expMap (q,z) := by
  ext i j
  exact normalLogMetricFamily_entry_symm g hg e expMap q z j i

theorem normalLogCoefficientFamily_entry_symm
    (g : MetricField n) (hg : ∀ x,(g x).PosDef)
    (e : Frame n) (expMap : X n × X n → X n) (q z : X n) (i j : I n) :
    normalLogCoefficientFamily g e expMap (q,z) i j =
      normalLogCoefficientFamily g e expMap (q,z) j i := by
  have hInv : ((normalLogMetricFamily g e expMap (q,z))⁻¹).transpose =
      (normalLogMetricFamily g e expMap (q,z))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,normalLogMetricFamily_transpose g hg e expMap q z]
  have hEntry := congrArg (fun M : Mat n => M i j) hInv
  exact congrArg (fun t : ℝ => Real.sqrt (normalLogMetricFamily g e expMap (q,z)).det * t) hEntry.symm

end WeightedCalderon.DistributionRegularity
