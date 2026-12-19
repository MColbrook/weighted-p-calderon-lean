module
public import NormalLogCoefficientJets
public import Proof.CalderonN.MetricCalculus
public import Proof.CalderonN.SmoothMetricFrame
public import Proof.CalderonN.GeodesicFlow
import Mathlib.Tactic

/-! Actual parameter-dependent framed normal metric and coefficient family.
Joint smoothness is derived from the actual exponential map and metric entries;
the determinant-positive tube is constructed from compactness. These are
normal-coordinate calculus tools, not a Green asymptotic assertion. Reused
CalderonN sources are attributed to OpenAICalderon (BSD-3-Clause); Mathlib is
Apache-2.0. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

def normalLogMetricFamily (g : MetricField n) (e : Frame n)
    (expMap : X n × X n → X n) (p : X n × X n) : Mat n :=
  framedNormalMetric g e expMap p.1 1 p.2

def normalLogCoefficientFamily (g : MetricField n) (e : Frame n)
    (expMap : X n × X n → X n) (p : X n × X n) (i j : I n) : ℝ :=
  Real.sqrt (normalLogMetricFamily g e expMap p).det *
    (normalLogMetricFamily g e expMap p)⁻¹ i j

theorem normalLogMetricFamily_scaling (g : MetricField n) (e : Frame n)
    (expMap : X n × X n → X n) (q z : X n) (t : ℝ) :
    normalLogMetricFamily g e expMap (q,t • z) =
      framedNormalMetric g e expMap q t z := by
  have hs : frameVector e q (t • z) = t • frameVector e q z := by
    simpa only [frameVectorLinear_apply] using (frameVectorLinear e q).map_smul t z
  ext i j
  simp only [normalLogMetricFamily, framedNormalMetric, normalPullbackMetricPair,
    hs, one_smul]

theorem normalLogCoefficientFamily_scaling (g : MetricField n) (e : Frame n)
    (expMap : X n × X n → X n) (q z : X n) (t : ℝ) (i j : I n) :
    normalLogCoefficientFamily g e expMap (q,t • z) i j =
      divergenceCoeff (framedNormalMetric g e expMap q t) z i j := by
  simp only [normalLogCoefficientFamily, normalLogMetricFamily_scaling, divergenceCoeff,
    chartVolume]

theorem contDiff_normalLogMetricFamily_entries
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap) (i j : I n) :
    ContDiff ℝ ∞ (fun p => normalLogMetricFamily g e expMap p i j) := by
  have hfr : ContDiff ℝ ∞ (fun p : X n × X n => frameVector e p.1 p.2) := by
    unfold frameVector
    exact ContDiff.sum fun k _ =>
      (((EuclideanSpace.proj k : X n →L[ℝ] ℝ).contDiff).comp contDiff_snd).smul
        ((he k).comp contDiff_fst)
  let input : X n × X n → X n × X n := fun p => (p.1,frameVector e p.1 p.2)
  have hinput : ContDiff ℝ ∞ input := contDiff_fst.prodMk hfr
  have hDE : ContDiff ℝ ∞ (fderiv ℝ expMap) :=
    (contDiff_infty_iff_fderiv.mp hExp).2
  have hJ (k : I n) : ContDiff ℝ ∞ (fun p : X n × X n =>
      fderiv ℝ expMap (input p) (0,e p.1 k)) :=
    (hDE.comp hinput).clm_apply (contDiff_const.prodMk ((he k).comp contDiff_fst))
  have hG (k l : I n) : ContDiff ℝ ∞ (fun p => g (expMap (input p)) k l) :=
    (hg k l).comp (hExp.comp hinput)
  have hproj (k : I n) : ContDiff ℝ ∞ (EuclideanSpace.proj k : X n →L[ℝ] ℝ) :=
    (EuclideanSpace.proj k : X n →L[ℝ] ℝ).contDiff
  have hsum := ContDiff.sum fun k (_ : k ∈ Finset.univ) =>
    ContDiff.sum fun l (_ : l ∈ Finset.univ) =>
      ((hG k l).mul ((hproj k).comp (hJ i))).mul ((hproj l).comp (hJ j))
  simpa only [normalLogMetricFamily, framedNormalMetric, normalPullbackMetricPair,
    one_smul, metricPair, input, Function.comp_apply, PiLp.proj_apply] using! hsum

theorem contDiffOn_normalLogCoefficientFamily
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap)
    (i j : I n) :
    ContDiffOn ℝ ∞ (fun p => normalLogCoefficientFamily g e expMap p i j)
      {p | 0 < (normalLogMetricFamily g e expMap p).det} := by
  have hM (k l : I n) : ContDiffOn ℝ ∞
      (fun p => normalLogMetricFamily g e expMap p k l)
      {p | 0 < (normalLogMetricFamily g e expMap p).det} :=
    (contDiff_normalLogMetricFamily_entries g hg e he expMap hExp k l).contDiffOn
  exact ((contDiffOn_det_of_entries hM).sqrt (fun p hp => ne_of_gt hp)).mul
    (contDiffOn_inv_entry_of_entries hM (fun p hp => ne_of_gt hp) i j)

theorem exists_normalLogMetricFamily_positive_tube
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap)
    (K : Set (X n)) (hK : IsCompact K)
    (hzero : ∀ q ∈ K, normalLogMetricFamily g e expMap (q,0) = 1) :
    ∃ r > 0, K ×ˢ Metric.closedBall (0 : X n) r ⊆
      {p | 0 < (normalLogMetricFamily g e expMap p).det} := by
  have hM (i j : I n) : ContDiffOn ℝ ∞
      (fun p => normalLogMetricFamily g e expMap p i j) univ :=
    (contDiff_normalLogMetricFamily_entries g hg e he expMap hExp i j).contDiffOn
  have hdet : Continuous (fun p => (normalLogMetricFamily g e expMap p).det) :=
    (contDiffOn_univ.mp (contDiffOn_det_of_entries hM)).continuous
  apply exists_closedBall_of_compact_zeroSlice hK (isOpen_lt continuous_const hdet)
  intro p hp
  have hz : p.2 = 0 := mem_singleton_iff.mp hp.2
  change 0 < (normalLogMetricFamily g e expMap (p.1,p.2)).det
  rw [hz,hzero p.1 hp.1,Matrix.det_one]
  norm_num

end WeightedCalderon.DistributionRegularity
