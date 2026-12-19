module

public import NativeOpenPoleJetsAtPoint
public import NativeOpenPoleJetRealization
public import Mathlib.Topology.MetricSpace.ProperSpace
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! The FULL native-distribution local Green pole-jet conclusion at EVERY observation point q: literal Green columns with poles in ANY prescribed nonempty open set avoiding q span exactly the original harmonic second-jet hyperplane; finite DISTINCT poles suffice and value/first jets are unrestricted. Actual cap/observation geometry is constructed. No column L1/GreenGerm/source smoothness/inverse/span certificate. Codex AI extends its attributed coordinate-zero native construction, reusing root arbitrary-point elliptic order, Mathlib Apache-2.0 proper balls/finite extraction and pinned OpenAICalderon BSD-3-Clause harmonic-jet algebra. -/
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


theorem native_local_green_second_jets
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


    (hConn : IsConnected (S : Set Y))
    (cOuter cInner : Y) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hInner : closure (Metric.ball cInner r) ⊆ Metric.ball cOuter R)
    (hOuter : closure (Metric.ball cOuter R) ⊆ (S : Set Y))
    (P : Y) (hP : P ∈ Metric.ball cInner r)
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUInner : U ⊆ Metric.ball cInner r) (hSep : P ∉ closure U) :
    let hPS : P ∈ (S : Set Y) :=
      hOuter (subset_closure (hInner (subset_closure hP)))
    let hUS : U ⊆ (S : Set Y) :=
      fun x hx => hOuter (subset_closure (hInner (subset_closure (hUInner hx))))
    let hPU : P ∉ U := fun hp => hSep (subset_closure hp)
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    let jet : U → CalderonPatch.ScalarSecondJet (m+1) :=
      offDiagonalOpenPoleSecondJet S.isOpen hg hHK hUS P hPS hPU
    Submodule.span ℝ (range jet) = (-CalderonPatch.laplaceOnSecondJet g P).ker ∧
      (∀ (c : ℝ) (b : Fin (m+1) → ℝ),
        ∃ v ∈ Submodule.span ℝ (range jet),v.1 = c ∧ v.2.1 = b) ∧
      ∃ (k : ℕ) (z : Fin k → U),Function.Injective z ∧
        LinearIndependent ℝ (fun i => jet (z i)) ∧
        Submodule.span ℝ (range (fun i => jet (z i))) =
          (-CalderonPatch.laplaceOnSecondJet g P).ker := by
  dsimp only
  let hPS : P ∈ (S : Set Y) :=
    hOuter (subset_closure (hInner (subset_closure hP)))
  let hUS : U ⊆ (S : Set Y) :=
    fun x hx => hOuter (subset_closure (hInner (subset_closure (hUInner hx))))
  let hPU : P ∉ U := fun hp => hSep (subset_closure hp)
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let jet : U → CalderonPatch.ScalarSecondJet (m+1) :=
    offDiagonalOpenPoleSecondJet S.isOpen hg hHK hUS P hPS hPU
  have hk : (-CalderonPatch.laplaceOnSecondJet g P).ker =
      (CalderonPatch.laplaceOnSecondJet g P).ker := by
    ext v
    change -(CalderonPatch.laplaceOnSecondJet g P v) = 0 ↔
      CalderonPatch.laplaceOnSecondJet g P v = 0
    exact neg_eq_zero
  have hs : Submodule.span ℝ (range jet) =
      (CalderonPatch.laplaceOnSecondJet g P).ker :=
    native_open_pointPole_secondJet_span_eq_harmonic_kernel_at_point
      hn S g hg T hT hSym G hG hToff hConn P hPS hU hUne hUS hPU
  refine ⟨hs.trans hk.symm,?_,?_⟩
  · intro c b
    exact native_open_pointPole_value_and_first_jets_unrestricted_at_point
      hn S g hg T hT hSym G hG hToff hConn P hPS hU hUne hUS hPU c b
  · obtain ⟨k,z,hz,hli,hspan⟩ :=
      exists_native_finite_actual_open_pointPole_secondJet_basis_at_point
        hn S g hg T hT hSym G hG hToff hConn P hPS hU hUne hUS hPU
    exact ⟨k,z,hz,hli,hspan.trans hk.symm⟩

end WeightedCalderon.DistributionRegularity
end
