module
public import NormalLogChartGeometry
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.LocalIntegrability
import Mathlib.Tactic

/-! Actual smoothness of the forward normal family and its logarithmic/power
model OFF the diagonal. Nonzero inverse coordinate follows from the genuine
normal forward identity, so no nonvanishing or parametrix smoothness certificate
is assumed. No continuity on the diagonal is asserted.
New assembly: Codex AI; attributed normal geometry and
PDEAtlas Apache-2.0 ordinary-kernel calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN PotentialTheory
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

theorem contDiff_normalLogChartFamily
    (e : Frame n) (he : ∀ i,ContDiff ℝ ∞ (fun q => e q i))
    (expMap : X n × X n → X n) (hExp : ContDiff ℝ ∞ expMap) :
    ContDiff ℝ ∞ (fun p : X n × X n => normalLogChartMap e expMap p.1 p.2) := by
  have hFrame : ContDiff ℝ ∞ (fun p : X n × X n => frameVector e p.1 p.2) := by
    unfold frameVector
    exact ContDiff.sum fun k _ =>
      (((EuclideanSpace.proj k : X n →L[ℝ] ℝ).contDiff).comp contDiff_snd).smul
        ((he k).comp contDiff_fst)
  exact hExp.comp (contDiff_fst.prodMk hFrame)

theorem normalLogChartMap_zero_of_normalCoordinates
    {Y Ω : Set (X n)} {g : MetricField n} {expMap : X n × X n → X n}
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (e : Frame n) {q : X n} (hq : q ∈ Y) :
    normalLogChartMap e expMap q 0 = q := by
  simpa only [normalLogChartMap,frameVector,PiLp.zero_apply,zero_smul,
    Finset.sum_const_zero] using hN.exp_zero hq

theorem normalLogInverse_ne_zero_of_forward
    {Y Ω : Set (X n)} {g : MetricField n} {expMap : X n × X n → X n}
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R)
    (e : Frame n) {x q z : X n} (hq : q ∈ Y)
    (hForward : normalLogChartMap e expMap q z = x) (hNe : x ≠ q) : z ≠ 0 := by
  intro hz
  apply hNe
  calc
    x = normalLogChartMap e expMap q z := hForward.symm
    _ = q := by rw [hz,normalLogChartMap_zero_of_normalCoordinates hN e hq]

theorem contDiffOn_normalLogParametrix_offDiagonal
    {Y Ω V : Set (X n)} {g : MetricField n} {expMap : X n × X n → X n}
    {R : X n → ℝ} (hN : NormalCoordinates Y Ω g expMap R) (hVY : V ⊆ Y)
    (e : Frame n) (D : Set (X n × X n)) (hD : IsOpen D)
    (Z : X n × X n → X n) (hZ : ContDiffOn ℝ ∞ Z D)
    (hVD : OffDiagonal V ⊆ D)
    (hForward : ∀ p ∈ OffDiagonal V,normalLogChartMap e expMap p.2 (Z p) = p.1) :
    ContDiffOn ℝ ∞ (fun p : X n × X n => fundamentalSolution n (Z p)) (OffDiagonal V) := by
  intro p hp
  have hNe : Z p ≠ 0 := normalLogInverse_ne_zero_of_forward hN e
    (hVY hp.2.1) (hForward p hp) hp.2.2
  exact ((contDiffAt_fundamentalSolution n (Z p) hNe).comp p
    (hZ.contDiffAt (hD.mem_nhds (hVD hp)))).contDiffWithinAt

end WeightedCalderon.DistributionRegularity
