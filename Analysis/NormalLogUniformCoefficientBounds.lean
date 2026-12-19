module
public import NormalLogNormalJets
public import LocalCompactVerticalTaylorBounds
public import PDE.FDeriv.PartialDeriv
import Mathlib.Tactic

/-! Uniform normal coefficient errors from the actual normal-coordinate jets.
The radius and all entry bounds are constructed before every pole in the compact
set. No Taylor budget, Green estimate, inverse, or representative is an input.
OpenAICalderon BSD-3-Clause normal geometry and Mathlib Apache-2.0 Taylor bounds
are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_normalLogCoefficientFamily_uniform_taylor
    {Y Ω : Set (X n)} (hΩ : IsOpen Ω) {L : ℝ} {g : MetricField n}
    (hgE : Elliptic Ω L g) (hL : 0 < L)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    {expMap : X n × X n → X n} (hExp : ContDiff ℝ ∞ expMap)
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (K : Set (X n)) (hK : IsCompact K) (hKY : K ⊆ Y) (hKΩ : K ⊆ Ω)
    (hframe : ∀ q ∈ K, ∀ i j, metricPair g q (e q i) (e q j) = if i = j then 1 else 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      K ×ˢ Metric.closedBall (0 : X n) r ⊆
        {p | 0 < (normalLogMetricFamily g e expMap p).det} ∧
      ∀ q ∈ K, ∀ z ∈ Metric.closedBall (0 : X n) r, ∀ i j : I n,
        |normalLogCoefficientFamily g e expMap (q,z) i j - (if i = j then 1 else 0)| ≤
          C * ‖z‖ ^ 2 ∧
        ∀ v : X n,
          |(fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,z)) (0,v)| ≤
            C * ‖z‖ * ‖v‖ := by
  obtain ⟨r,hr,hTube⟩ := exists_normalLogMetricFamily_positive_tube g hg e he expMap hExp K hK
    (fun q hq => normalLogMetricFamily_zero hN (hKY hq) e (hframe q hq))
  let S : Set (X n × X n) := {p | 0 < (normalLogMetricFamily g e expMap p).det}
  have hS : IsOpen S := isOpen_normalLogMetricFamily_positive g hg e he expMap hExp
  have hEntry (i j : I n) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ q ∈ K, ∀ z ∈ Metric.closedBall (0 : X n) r,
        |normalLogCoefficientFamily g e expMap (q,z) i j -
          normalLogCoefficientFamily g e expMap (q,0) i j| ≤ c * ‖z‖ ^ 2 ∧
        ∀ v : X n,
          |(fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,z)) (0,v)| ≤
            c * ‖z‖ * ‖v‖ := by
    have hz (q : X n) (hq : q ∈ K) (v : X n) :
        (fderiv ℝ (fun p => normalLogCoefficientFamily g e expMap p i j) (q,0)) (0,v) = 0 :=
      normalLogCoefficientFamily_vertical_first_zero hΩ hgE hL hg e he hExp hN
        (hKY hq) (hKΩ hq) (hframe q hq) v i j
    simpa only [Real.norm_eq_abs] using
      exists_local_compact_vertical_zero_jet_bounds S hS
        (fun p => normalLogCoefficientFamily g e expMap p i j)
        (contDiffOn_normalLogCoefficientFamily g hg e he expMap hExp i j)
        K hK r hr.le hTube hz
  choose c hc hBound using hEntry
  let C : ℝ := ∑ i : I n, ∑ j : I n, c i j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hc i j))
  have hcC (i j : I n) : c i j ≤ C := by
    exact (Finset.single_le_sum (fun j _ => hc i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hc i j)) (Finset.mem_univ i))
  refine ⟨r,C,hr,hC,hTube,?_⟩
  intro q hq z hz i j
  obtain ⟨hval,hderiv⟩ := hBound i j q hq z hz
  rw [normalLogCoefficientFamily_zero hN (hKY hq) e (hframe q hq) i j] at hval
  refine ⟨hval.trans (mul_le_mul_of_nonneg_right (hcC i j) (sq_nonneg _)),?_⟩
  intro v
  exact (hderiv v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcC i j) (norm_nonneg z)) (norm_nonneg v))

end WeightedCalderon.DistributionRegularity
