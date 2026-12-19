module

public import NativePointPoleSecondJetSpanAtPoint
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


theorem native_open_pointPole_secondJet_span_eq_harmonic_kernel_at_point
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

    (hConn : IsConnected (S : Set Y)) (q : Y) (hq : q ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (hqU : q ∉ U) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    Submodule.span ℝ (range (offDiagonalOpenPoleSecondJet S.isOpen hg hHK
      hUS q hq hqU)) = (CalderonPatch.laplaceOnSecondJet g q).ker := by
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
  obtain ⟨R,hR,hBR⟩ := Metric.isOpen_iff.mp S.isOpen q hq
  let Kobs : Compacts Y := ⟨Metric.closedBall q (R/2),isCompact_closedBall _ _⟩
  have hKobsS : (Kobs : Set Y) ⊆ (S : Set Y) := by
    intro x hx
    apply hBR
    change dist x q < R
    have hd : dist x q ≤ R/2 := hx
    linarith
  have hCapSpan := native_pointPole_secondJet_span_eq_harmonic_kernel_at_point
    hn S g hg T hT hSym G hG hToff hConn q hq
    Kcap Kobs (hKcapU.trans hUS) hKobsS
    (Metric.closedBall_mem_nhds q (by positivity : 0 < R/2))
    (fun hx => hqU (hKcapU hx))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity : 0 < r/2))
    Metric.ball_subset_closedBall
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    change CalderonPatch.laplaceOnSecondJet g q
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hHK.harmonic_left S.isOpen hg (hUS z.property)).2 q
      ⟨hq,fun he => hqU ((mem_singleton_iff.mp he) ▸ z.property)⟩
  · rw [← hCapSpan]
    apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,hKcapU z.property⟩,rfl⟩

theorem exists_native_finite_actual_open_pointPole_secondJet_basis_at_point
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

    (hConn : IsConnected (S : Set Y)) (q : Y) (hq : q ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (hqU : q ∉ U) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    ∃ (k : ℕ) (a : Fin k → U),
      Function.Injective a ∧
      LinearIndependent ℝ (fun i => offDiagonalOpenPoleSecondJet S.isOpen hg hHK
        hUS q hq hqU (a i)) ∧
      Submodule.span ℝ (range fun i => offDiagonalOpenPoleSecondJet S.isOpen hg hHK
        hUS q hq hqU (a i)) = (CalderonPatch.laplaceOnSecondJet g q).ker := by
  classical
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let L := offDiagonalOpenPoleSecondJet S.isOpen hg hHK hUS q hq hqU
  obtain ⟨ι,a,_,hsp,hLI⟩ := exists_linearIndependent' (K := ℝ) L
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  have hLI' := hLI.comp d.symm d.symm.injective
  refine ⟨Fintype.card ι,a ∘ d.symm,?_,hLI',?_⟩
  · intro i j hij
    apply hLI'.injective
    exact congrArg L hij
  · have hRange : range (L ∘ (a ∘ d.symm)) = range (L ∘ a) :=
      d.symm.surjective.range_comp (L ∘ a)
    change Submodule.span ℝ (range (L ∘ (a ∘ d.symm))) = _
    rw [hRange,hsp]
    exact native_open_pointPole_secondJet_span_eq_harmonic_kernel_at_point
      hn S g hg T hT hSym G hG hToff hConn q hq hU hUne hUS hqU

theorem native_open_pointPole_value_and_first_jets_unrestricted_at_point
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

    (hConn : IsConnected (S : Set Y)) (q : Y) (hq : q ∈ (S : Set Y))
    {U : Set Y} (hU : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ (S : Set Y))
    (hqU : q ∉ U) (c : ℝ) (b : Fin (m+1) → ℝ) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    ∃ v ∈ Submodule.span ℝ (range (offDiagonalOpenPoleSecondJet S.isOpen hg hHK
      hUS q hq hqU)), v.1 = c ∧ v.2.1 = b := by
  dsimp only
  obtain ⟨w,hw,hLw⟩ := CalderonPatch.exists_harmonicJet_with_first g q (hg.2 q hq) b
  let v : CalderonPatch.ScalarSecondJet (m+1) := (c,w.2.1,w.2.2)
  have hLv : CalderonPatch.laplaceOnSecondJet g q v = 0 := by
    have he : CalderonPatch.laplaceOnSecondJet g q v =
        CalderonPatch.laplaceOnSecondJet g q w := by
      rw [CalderonPatch.laplaceOnSecondJet_apply,CalderonPatch.laplaceOnSecondJet_apply]
    exact he.trans hLw
  refine ⟨v,?_,rfl,hw⟩
  rw [native_open_pointPole_secondJet_span_eq_harmonic_kernel_at_point
    hn S g hg T hT hSym G hG hToff hConn q hq hU hUne hUS hqU]
  exact LinearMap.mem_ker.mpr hLv


end WeightedCalderon.DistributionRegularity
end
