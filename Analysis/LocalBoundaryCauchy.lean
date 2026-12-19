module

public import SmoothMetricExtension
public import PDE.Analysis.Calculus.LocalExtension
public import Proof.CalderonPatch.BoundaryCauchy

/-!
# Actual boundary Cauchy uniqueness from local smooth metric and function data

The global smooth SPD metric and global smooth function required by the
reused Cauchy proof are constructed from their actual local germs. A true
ball retains the literal equation and both actual Cauchy data; smooth
pasting and scalar unique continuation then give the actual local zero
conclusion. No global extension or Cauchy-uniqueness certificate survives.
This is a flat coordinate face theorem; actual curved-boundary/chart and
conormal-to-normal identifications remain separate. Author: Codex AI
Codex AI. Reuses the pinned/recorded OpenAICalderon Cauchy
proof, PDEAtlas local extension and Mathlib/EllipticPDE smooth cutoffs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
theorem laplace_eq_zero_near_flat_boundary_cauchy (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (u : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (i : Fin n)
    (hH : EqOn (CalderonN.laplace g u) 0 (U ∩ {x | 0 < x i}))
    (h0 : EqOn u 0 (CalderonPatch.boundaryFace U i))
    (h1 : EqOn (CalderonN.coordDeriv i u) 0 (CalderonPatch.boundaryFace U i))
    (P : CalderonN.X n) (hP : P ∈ U) (hPi : P i = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧
      EqOn u 0 (Metric.ball P r ∩ {x | 0 < x i}) := by
  obtain ⟨V,G,hV,hPV,hVU,hG,hGg⟩ := exists_global_smoothMetric_of_local U hU g hg P hP
  have hu' : ContDiffOn ℝ (⊤ : ℕ∞) u U := hu
  obtain ⟨v,hv,_,huv⟩ := hu'.exists_contDiff_compactSupport_eventuallyEq hU hP
  obtain ⟨W,hW,hWo,hPW⟩ := eventually_nhds_iff.mp huv
  have hN : U ∩ V ∩ W ∈ 𝓝 P := inter_mem (inter_mem (hU.mem_nhds hP) (hV.mem_nhds hPV)) (hWo.mem_nhds hPW)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hBU : Metric.ball P r ⊆ U := fun _ hx ↦ (hball hx).1.1
  have hMetric : EqOn G g (Metric.ball P r) := fun _ hx ↦ hGg (hball hx).1.2
  have hvu : EqOn v u (Metric.ball P r) := fun x hx ↦ (hW x (hball hx).2).symm
  have hHv : EqOn (CalderonN.laplace G v) 0 (Metric.ball P r ∩ {x | 0 < x i}) := by
    intro x hx
    exact (CalderonN.laplace_congrOn Metric.isOpen_ball hMetric hvu hx.1).trans (hH ⟨hBU hx.1,hx.2⟩)
  have h0v : EqOn v 0 (CalderonPatch.boundaryFace (Metric.ball P r) i) := by
    intro x hx
    exact (hvu hx.1).trans (h0 ⟨hBU hx.1,hx.2⟩)
  have h1v : EqOn (CalderonN.coordDeriv i v) 0 (CalderonPatch.boundaryFace (Metric.ball P r) i) := by
    intro x hx
    exact (coordDeriv_eq_of_eqOn Metric.isOpen_ball v u hvu i hx.1).trans (h1 ⟨hBU hx.1,hx.2⟩)
  have hFace : (CalderonPatch.boundaryFace (Metric.ball P r) i).Nonempty :=
    ⟨P,Metric.mem_ball_self hr,hPi⟩
  have hZero := CalderonPatch.laplace_eq_zero_of_flat_boundary_cauchy hG Metric.isOpen_ball
    (Metric.isConnected_ball hr) hFace hv hHv h0v h1v
  refine ⟨r,hr,hBU,?_⟩
  intro x hx
  exact (hvu hx.1).symm.trans (hZero hx)

end WeightedCalderon.ConductivityMetric
