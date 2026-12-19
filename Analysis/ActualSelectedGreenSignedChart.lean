module
public import ActualHarmonicKernelSmoothChart
public import ActualMatchedMetricWindow
public import AnnularGreenSmoothChart
public import PairedSmoothCharts
/-! A selected measured Green kernel is transported onto a true signed
physical collar room. The ball, actual restricted chart, nonzero Jacobian,
smooth pulled metric, BOTH harmonic equations and annular Green law are all
constructed from the genuine selected window and actual smooth map/inverse.
No transformed native distribution or Green-germ certificate is supplied.
Codex AI; actual selected native metric laws and
attributed annular chart change of variables reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN Metric
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_selected_green_in_signed_source_chart
    (D0 D : SmoothBoundedDomain (m+1))
    (g : MetricField (m+1)) (hg : SmoothMetric univ g) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase
      (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set Y) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set Y))
    (W : Set Y)
    (w : ActualMatchedKernelWindow D0 D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA Q W)
    (Φ : OpenPartialHomeomorph Y Y)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (P : Y) (hP : P∈frontier (D0.carrier : Set Y))
    (hPSource : P∈Φ.source) (hFix : Φ P=P)
    (V : Set Y) (hV : IsOpen V) (hPV : P∈V) :
    let H := actualMatchedKernelFunction D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA w.residual
    ∃ r : ℝ,0<r ∧ ball P r⊆V ∧ ball P r⊆Φ.source ∧
      MapsTo Φ (ball P r) (w.room : Set Y) ∧
      SmoothMetric (ball P r) (pullbackMetric g Φ) ∧
      OffDiagonalHarmonicKernel (ball P r) (pullbackMetric g Φ)
        (fun z => H (Φ z.1,Φ z.2)) ∧
      AnnularGreenGerm (ball P r) (pullbackMetric g Φ)
        (fun z => H (Φ z.1,Φ z.2)) := by
  dsimp only
  let H := actualMatchedKernelFunction D (divergenceCoeff g)
    (smoothMetric_divergenceCoeff_global g hg) hA w.residual
  let hgN : SmoothMetric (w.room : Set Y) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ _)⟩
  obtain ⟨hT,hSym,hSmooth,hOff⟩ :=
    ActualMatchedKernelWindow.metric_native_on_subroom D0 D g hg hA Q W w w.room le_rfl
  have hHK : OffDiagonalHarmonicKernel (w.room : Set Y) g H :=
    native_metric_green_offDiagonal_harmonic_kernel (Nat.succ_pos m)
      w.room g hgN _ hT hSym H hSmooth hOff
  have hAnn : AnnularGreenGerm (w.room : Set Y) g H :=
    AnnularGreenGerm.of_native (Nat.succ_pos m)
      w.room g hgN _ hT hSym H hSmooth hOff
  have hImage : Φ P∈(w.room : Set Y) := hFix.symm ▸ w.frontier_inside hP
  have hMapN : Φ ⁻¹' (w.room : Set Y)∈𝓝 P :=
    (hΦ.continuousOn.continuousAt (Φ.open_source.mem_nhds hPSource)).eventually
      (w.room.isOpen.mem_nhds hImage)
  have hN : (V∩Φ.source)∩Φ ⁻¹' (w.room : Set Y)∈𝓝 P :=
    inter_mem (inter_mem (hV.mem_nhds hPV) (Φ.open_source.mem_nhds hPSource)) hMapN
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hBV : ball P r⊆V := fun x hx => (hBall hx).1.1
  have hBS : ball P r⊆Φ.source := fun x hx => (hBall hx).1.2
  have hBM : MapsTo Φ (ball P r) (w.room : Set Y) := fun x hx => (hBall hx).2
  obtain ⟨e,heSource,heTarget,heFun,heInv,he,hei⟩ :=
    restrict_smooth_chart_to_open_target Φ.symm hΦi
      (by simpa using hΦ) isOpen_ball (by simpa using hBS)
  have hInv : (e.symm : Y→Y)=Φ := by
    simpa only [OpenPartialHomeomorph.symm_symm] using heInv
  have heN : e.source⊆(w.room : Set Y) := by
    intro x hx
    have hx0 : x∈Φ.target := by
      rw [heSource] at hx
      exact hx.1
    have heBall : Φ.symm x∈ball P r := by
      have hh := e.map_source hx
      rwa [heTarget,heFun] at hh
    have hh := hBM heBall
    rwa [Φ.right_inv hx0] at hh
  have hgE : SmoothMetric e.source g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ _)⟩
  have hJac : ∀ x∈e.target,(coordinateJacobian e.symm x).det≠0 :=
    fun x hx => coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hei he hx)
  have hgPull := smoothMetric_pullbackMetric_of_contDiffOn
    e.open_target hg hei (fun _ _ => mem_univ _) hJac
  have hHKE : OffDiagonalHarmonicKernel e.source g H := by
    refine ⟨hHK.1.mono (fun z hz => ⟨heN hz.1,heN hz.2.1,hz.2.2⟩),?_,?_⟩
    · intro y hy
      have hh := hHK.2.1 y (heN hy)
      exact ⟨hh.1.mono (fun x hx => ⟨heN hx.1,hx.2⟩),
        fun x hx => hh.2 x ⟨heN hx.1,hx.2⟩⟩
    · intro x hx
      have hh := hHK.2.2 x (heN hx)
      exact ⟨hh.1.mono (fun y hy => ⟨heN hy.1,hy.2⟩),
        fun y hy => hh.2 y ⟨heN hy.1,hy.2⟩⟩
  have hHKPull := OffDiagonalHarmonicKernel.actual_smooth_chart_pullback
    e he hei g hgE H hHKE
  have hAnnPull := AnnularGreenGerm.inSmoothSourceChart
    w.room.isOpen hgN hAnn e heN he hei
  rw [heTarget,hInv] at hgPull hHKPull hAnnPull
  exact ⟨r,hr,hBV,hBS,hBM,hgPull,hHKPull,hAnnPull⟩

end WeightedCalderon.PhysicalExterior
