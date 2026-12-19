module

public import NativeMetricSecondJetRangeAtPoint
public import NativePointPoleSecondJetSpan
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Literal native Green COLUMN second jets span the full original harmonic hyperplane at ANY observation point q. Actual arbitrary-q compact-source range, separated integral pairing, native symmetry and finite-dimensional dual separation derive the span, with no column L1/GreenGerm/source smoothness certificate. Codex AI extends its attributed coordinate-zero native proof; root PointLaplaceOrderAt, Mathlib Apache-2.0 dual separation and pinned OpenAICalderon BSD-3-Clause jet algebra are reused. -/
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


theorem native_pointPole_secondJet_span_eq_harmonic_kernel_at_point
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
    (Kcap Kobs : Compacts Y)
    (hKcapS : (Kcap : Set Y) ⊆ (S : Set Y))
    (hKobsS : (Kobs : Set Y) ⊆ (S : Set Y))
    (hKobsq : (Kobs : Set Y) ∈ 𝓝 q)
    (hqKcap : q ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y)) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    Submodule.span ℝ (range (offDiagonalCompactPoleSecondJet S.isOpen hg hHK
      Kcap hKcapS q hq hqKcap)) = (CalderonPatch.laplaceOnSecondJet g q).ker := by
  classical
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let jet := offDiagonalCompactPoleSecondJet S.isOpen hg hHK Kcap hKcapS q hq hqKcap
  let R := Submodule.span ℝ (range jet)
  obtain ⟨J,hJ,hRange⟩ := exists_native_metric_cap_full_secondJet_range_at_point
    hn S g hg T hT hSym G hG hToff hConn q hq
    Kcap Kobs hKcapS hKobsS hKobsq hqKcap hV hVne hVKcap
  have hAnnihilate (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
      (hD : ∀ y : Kcap, D (jet y) = 0) (f : 𝓓_{Kcap}(Y,ℝ)) :
      D (J f) = 0 := by
    have hqf : q ∉ tsupport (f : Y → ℝ) :=
      fun h => hqKcap (f.tsupport_subset h)
    obtain ⟨_hI,hPair⟩ := native_metric_source_secondJet_integral_off_support
      S g hg T hT hSym G hG hToff Kcap hKcapS q hq f hqf D
    calc
      D (J f) = ∫ y, (chartVolume g y*f y) *
          offDiagonalParameterJet S.isOpen hg hHK q hq D y := by
        rw [hJ]
        exact hPair
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with y
        change (chartVolume g y*f y) *
          offDiagonalParameterJet S.isOpen hg hHK q hq D y = (0 : ℝ)
        by_cases hyK : y ∈ (Kcap : Set Y)
        · have hyP : y ≠ q := fun he => hqKcap (he ▸ hyK)
          have hy : y ∈ (S : Set Y) \ {q} :=
            ⟨hKcapS hyK,fun he => hyP (mem_singleton_iff.mp he)⟩
          have hPy : q ∈ (S : Set Y) \ {y} :=
            ⟨hq,fun he => hyP (mem_singleton_iff.mp he).symm⟩
          have hSymNear : (fun x => G (y,x)) =ᶠ[𝓝 q] (fun x => G (x,y)) := by
            filter_upwards [(S.isOpen.sdiff isClosed_singleton).mem_nhds hPy] with x hx
            exact native_metric_green_offDiagonal_symmetry S g hg T hSym G hG hToff
              y (hKcapS hyK) x hx.1 (fun he => hx.2 (mem_singleton_iff.mpr he.symm))
          have hJet :
              CalderonPatch.smoothSecondJet (S.isOpen.sdiff isClosed_singleton) hPy
                (fun x => G (y,x)) (hHK.harmonic_right S.isOpen hg (hKcapS hyK)).1 =
                jet ⟨y,hyK⟩ := by
            exact CalderonPatch.smoothSecondJet_congr_germ
              (S.isOpen.sdiff isClosed_singleton) (S.isOpen.sdiff isClosed_singleton)
              hPy hPy (hHK.harmonic_right S.isOpen hg (hKcapS hyK)).1
              (hHK.harmonic_left S.isOpen hg (hKcapS hyK)).1 hSymNear
          have hz : offDiagonalParameterJet S.isOpen hg hHK q hq D y = 0 := by
            dsimp only [offDiagonalParameterJet]
            rw [dite_eq_left hy,hJet]
            exact hD ⟨y,hyK⟩
          rw [hz,mul_zero]
        · rw [show f y = 0 from image_eq_zero_of_notMem_tsupport
            (fun ht => hyK (f.tsupport_subset ht)),mul_zero,zero_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change CalderonPatch.laplaceOnSecondJet g q
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hHK.harmonic_left S.isOpen hg (hKcapS y.property)).2 q
      ⟨hq,fun he => hqKcap ((mem_singleton_iff.mp he) ▸ y.property)⟩
  · intro v hv
    by_contra hvR
    obtain ⟨D,hDv,hMap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show v ∉ R from hvR) inferInstance
    have hD : ∀ y : Kcap, D (jet y) = 0 := by
      intro y
      have hy : D (jet y) ∈ R.map D :=
        Submodule.mem_map.mpr ⟨jet y,Submodule.subset_span (mem_range_self y),rfl⟩
      rwa [hMap,Submodule.mem_bot] at hy
    obtain ⟨f,hf⟩ := LinearMap.mem_range.mp (hRange.symm ▸ hv)
    have hz := hAnnihilate D hD f
    change D (J.toLinearMap f) = 0 at hz
    rw [hf] at hz
    exact hDv hz


end WeightedCalderon.DistributionRegularity
end
