module

public import NativePointPoleSecondJetSpan
public import Mathlib.Topology.MetricSpace.ProperSpace
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Literal native Green pole jet span in ANY prescribed nonempty open source region at coordinate 0. Actual compact cap and observation neighborhood are constructed, with no supplied geometry, smooth-source, inverse, column L1 or GreenGerm. New AI assembly Codex AI adapts root OpenPoleSecondJetSpan, whose author is disclosed; actual native range and Mathlib Apache-2.0 proper balls/finite extraction reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))


def offDiagonalOpenPoleSecondJet
    {S U : Set Y} (hS : IsOpen S) {g : MetricField (m+1)}
    (hg : SmoothMetric S g) {G : Y × Y → ℝ}
    (hG : OffDiagonalHarmonicKernel S g G)
    (hUS : U ⊆ S) (q : Y) (hq : q ∈ S) (hqU : q ∉ U) (y : U) :
    CalderonPatch.ScalarSecondJet (m+1) :=
  CalderonPatch.smoothSecondJet (hS.sdiff isClosed_singleton)
    (show q ∈ S \ {(y : Y)} from
      ⟨hq,fun he => hqU ((mem_singleton_iff.mp he) ▸ y.property)⟩)
    (fun x => G (x,y)) (hG.harmonic_left hS hg (hUS y.property)).1

theorem native_open_pointPole_secondJet_span_eq_harmonic_kernel_zero
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g : MetricField (m+1)) (hg : SmoothMetric (S : Set Y) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set Y))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : Y × Y → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set Y)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (h0U : (0 : Y) ∉ U) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    Submodule.span ℝ (range (offDiagonalOpenPoleSecondJet S.isOpen hg hHK
      hUS 0 h0 h0U)) = (CalderonPatch.laplaceOnSecondJet g 0).ker := by
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  obtain ⟨y,hy⟩ := hUne
  obtain ⟨r,hr,hBr⟩ := Metric.isOpen_iff.mp hU y hy
  let Kcap : Compacts Y := ⟨Metric.closedBall y (r/2),isCompact_closedBall _ _⟩
  have hKcapU : (Kcap : Set Y) ⊆ U := by
    intro x hx
    apply hBr
    change dist x y < r
    have hd : dist x y ≤ r/2 := hx
    linarith
  obtain ⟨R,hR,hBR⟩ := Metric.isOpen_iff.mp S.isOpen 0 h0
  let Kobs : Compacts Y := ⟨Metric.closedBall 0 (R/2),isCompact_closedBall _ _⟩
  have hKobsS : (Kobs : Set Y) ⊆ (S : Set Y) := by
    intro x hx
    apply hBR
    change dist x 0 < R
    have hd : dist x 0 ≤ R/2 := hx
    linarith
  have hCapSpan := native_pointPole_secondJet_span_eq_harmonic_kernel_zero
    hn S g hg T hT hSym G hG hToff hConn h0
    Kcap Kobs (hKcapU.trans hUS) hKobsS
    (Metric.closedBall_mem_nhds 0 (by positivity : 0 < R/2))
    (fun hx => h0U (hKcapU hx))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity : 0 < r/2))
    Metric.ball_subset_closedBall
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    change CalderonPatch.laplaceOnSecondJet g 0
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hHK.harmonic_left S.isOpen hg (hUS z.property)).2 0
      ⟨h0,fun he => h0U ((mem_singleton_iff.mp he) ▸ z.property)⟩
  · rw [← hCapSpan]
    apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,hKcapU z.property⟩,rfl⟩

end WeightedCalderon.DistributionRegularity
end
