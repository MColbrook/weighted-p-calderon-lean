module
public import PlanarNativeMetricLogRemainder
public import PlanarLogGreenDerivativeBridge
public import AnnularGreenRestriction
import Mathlib.Tactic

/-! Sharp planar positive-order BOTH-variable joint derivatives of the ORIGINAL
native Green kernel. The bounded logarithmic value premise of the generic
annular bridge is discharged by the actual native parametrix theorem. ONE
radius precedes ALL derivative orders; no value or derivative certificate is
a caller input. New AI assembly: Codex AI; root's separately
reviewed shifted-jet/elliptic bridge and all original provenance are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN
open WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nativeMetricGreen_planar_sharp_bounds_all_orders
    (S : Opens E) (g : MetricField 2) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by norm_num) S S g hg psi) =
        ∫ x,psi (x,x) * chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi = T (nativeProductTestSwap S S psi))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E × E => chartVolume g p.1 * G p * chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (h0 : (0 : E) ∈ (S : Set E)) :
    ∃ rho > 0,Metric.closedBall (0 : E) rho ⊆ (S : Set E) ∧
      (∃ C0 : ℝ,0 ≤ C0 ∧ ∀ x ∈ Metric.closedBall (0 : E) rho,
        ∀ y ∈ Metric.closedBall (0 : E) rho,x ≠ y →
          |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)| ≤ C0) ∧
      ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧
        ∀ x ∈ Metric.closedBall (0 : E) rho,∀ y ∈ Metric.closedBall (0 : E) rho,
          x ≠ y → ∀ k : ℕ,0 < k → k ≤ j →
            ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C / dist x y^k := by
  obtain ⟨r0,hr0,hBall0,C0,hC0,hLog⟩ :=
    exists_native_metric_green_planar_log_bound S g hg T hT hSym G hG hToff 0 h0
  obtain ⟨U,gE,hU,h0U,hUS,hgE,hEq⟩ :=
    exists_global_smoothMetric_of_local (S : Set E) S.isOpen g hg 0 h0
  have hAnn := AnnularGreenGerm.of_native (by norm_num) S g hg T hT hSym G hG hToff
  have hAnnE : AnnularGreenGerm U gE G :=
    hAnn.restrict_congr_metric S.isOpen hU hUS hg (fun x hx => (hEq hx).symm)
  obtain ⟨r1,hr1,hBall1,hDeriv⟩ :=
    planar_log_regular_part_implies_sharp_derivatives
      hU h0U hgE hAnnE r0 C0 hr0 hC0 hLog
  let rho : ℝ := min r0 r1
  have hrho : 0 < rho := lt_min hr0 hr1
  have hSub0 : Metric.closedBall (0 : E) rho ⊆ Metric.closedBall (0 : E) r0 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hSub1 : Metric.closedBall (0 : E) rho ⊆ Metric.closedBall (0 : E) r1 :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨rho,hrho,hSub0.trans hBall0,
    ⟨C0,hC0,fun x hx y hy hxy => hLog x (hSub0 hx) y (hSub0 hy) hxy⟩,?_⟩
  intro j
  obtain ⟨C,hC,hj⟩ := hDeriv j
  exact ⟨C,hC,fun x hx y hy hxy k hk hkJ =>
    hj x (hSub1 hx) y (hSub1 hy) hxy k hk hkJ⟩

end WeightedCalderon.DistributionRegularity
