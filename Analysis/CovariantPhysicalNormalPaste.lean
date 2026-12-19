module
public import CanonicalPhysicalNormalPaste
public import ChartMetricPointReconstruction
public import ProductAmbientNormalChart
import Mathlib.Tactic

/-! Actual physical metric paste from COVARIANT coordinate metric normal jets.
The coordinate metric is pasted by its real native normal jets; the actual
inverse chart Jacobian reconstructs the SAME physical piecewise field. Raw
physical matrix jets are neither assumed nor silently identified with these
covariant jets. All chart restrictions and derivative invertibility are real.
Reuse: the attributed canonical local paste, actual inverse tensor
reconstruction and signed continuous-linear coordinate conversion.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch.BoundaryLayer
open WeightedCalderon.InterfaceGluing
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem contDiffAt_physical_metric_paste_of_covariant_normal_jets
    (Ω U : Set Y) (hU : IsOpen U)
    (A₁ A₂ : MetricField (m+1))
    (hA₁ : SmoothMetric U A₁) (hA₂ : SmoothMetric U A₂)
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (S : Set Y) (hS : IsOpen S) (hSe : S ⊆ e.source) (hMap : MapsTo e S U)
    (hSide : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    (O : Set (X m)) (hO : IsOpen O)
    (hNormal : ∀ (k : ℕ) (y : X m),y ∈ O →
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric A₁ e (signedLayerCoordinates q))
        (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric A₂ e (signedLayerCoordinates q))
        (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)))
    (p : X m) (hp : p ∈ O) (hpS : signedLayerCoordinates (p,(0 : ℝ)) ∈ S) :
    ∀ i j,ContDiffAt ℝ ∞
      (fun z => physicalNormalPaste Ω A₂ A₁ z i j)
      (e (signedLayerCoordinates (p,0))) := by
  classical
  have hJac : ∀ z ∈ S,(coordinateJacobian e z).det ≠ 0 := by
    intro z hz
    exact coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart he hi (hSe hz))
  have hC₁ : SmoothMetric S (pullbackMetric A₁ e) :=
    smoothMetric_pullbackMetric_of_contDiffOn hS hA₁ (he.mono hSe) hMap hJac
  have hC₂ : SmoothMetric S (pullbackMetric A₂ e) :=
    smoothMetric_pullbackMetric_of_contDiffOn hS hA₂ (he.mono hSe) hMap hJac
  let D : Set (X m × ℝ) := signedLayerCoordinates ⁻¹' S
  have hD : IsOpen D := hS.preimage signedLayerCoordinates.continuous
  let f : X m × ℝ → Mat (m+1) :=
    fun q => pullbackMetric A₁ e (signedLayerCoordinates q)
  let g : X m × ℝ → Mat (m+1) :=
    fun q => pullbackMetric A₂ e (signedLayerCoordinates q)
  have hf : ContDiffOn ℝ ∞ f D :=
    (contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hC₁.1 i j))).comp
      signedLayerCoordinates.contDiff.contDiffOn (fun _ hz => hz)
  have hg : ContDiffOn ℝ ∞ g D :=
    (contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hC₂.1 i j))).comp
      signedLayerCoordinates.contDiff.contDiffOn (fun _ hz => hz)
  have hJ : ContDiffAt ℝ ∞ (smoothJetJoin f g) (p,0) :=
    contDiffAt_smoothJetJoin_of_local_normal_jets D hD O hO f g
      (hf.mono inter_subset_right) hg hNormal p hp hpS
  let M : MetricField (m+1) := physicalNormalPaste Ω A₂ A₁
  let B : X m × ℝ → Mat (m+1) :=
    fun q => pullbackMetric M e (signedLayerCoordinates q)
  have hEq : EqOn B (smoothJetJoin f g) D := by
    intro q hq
    have hzE : signedLayerCoordinates q ∈ e.source := hSe hq
    have hSideQ : e (signedLayerCoordinates q) ∈ Ω ↔ 0 < q.2 :=
      hSide (signedLayerCoordinates q) hzE
    by_cases hs : q ∈ lowerHalfSpace (X m)
    · have hn : e (signedLayerCoordinates q) ∉ Ω :=
        fun h => (not_lt_of_ge hs.2) (hSideQ.mp h)
      simp only [B,M,f,g,pullbackMetric,physicalNormalPaste,smoothJetJoin,
        Set.piecewise_eq_of_mem _ _ _ hs,Set.piecewise_eq_of_notMem _ _ _ hn]
    · have hPos : 0 < q.2 := lt_of_not_ge (fun hn => hs ⟨mem_univ _,hn⟩)
      have hIn := hSideQ.mpr hPos
      simp only [B,M,f,g,pullbackMetric,physicalNormalPaste,smoothJetJoin,
        Set.piecewise_eq_of_notMem _ _ _ hs,Set.piecewise_eq_of_mem _ _ _ hIn]
  have hB : ContDiffAt ℝ ∞ B (p,0) :=
    hJ.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (hD.mem_nhds hpS))
  have hCoord : ContDiffAt ℝ ∞ (pullbackMetric M e)
      (signedLayerCoordinates (p,0)) := by
    have hCompose := hB.comp (signedLayerCoordinates (p,0))
      signedLayerCoordinates.symm.contDiff.contDiffAt
    change ContDiffAt ℝ ∞
      (fun z => pullbackMetric M e (signedLayerCoordinates
        (signedLayerCoordinates.symm z))) (signedLayerCoordinates (p,0)) at hCompose
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hCompose
  apply contDiffAt_metric_entries_of_actual_chart_pullback e he hi M (hSe hpS)
  intro i j
  exact contDiffAt_pi.mp (contDiffAt_pi.mp hCoord i) j

end WeightedCalderon.GreenSource
