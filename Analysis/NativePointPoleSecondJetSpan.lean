module

public import NativeMetricSecondJetRange
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Literal native off-diagonal Green column second jets span the full harmonic hyperplane at coordinate 0. The actual compact-source full range and genuine density-weighted jet pairing derive this by finite-dimensional dual separation; native distribution symmetry supplies the true column/parameter germ equality. No column L1, GreenGerm or smooth-source premise. New AI assembly Codex AI adapts root PointPoleSecondJetSpan (root authorship disclosed), with pinned OpenAICalderon BSD-3-Clause jet calculus and Mathlib Apache-2.0 dual separation reused. -/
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


def offDiagonalCompactPoleSecondJet
    {S : Set Y} (hS : IsOpen S) {g : MetricField (m+1)}
    (hg : SmoothMetric S g) {G : Y × Y → ℝ}
    (hG : OffDiagonalHarmonicKernel S g G)
    (H : Compacts Y) (hHS : (H : Set Y) ⊆ S)
    (q : Y) (hq : q ∈ S) (hqH : q ∉ (H : Set Y)) (y : H) :
    CalderonPatch.ScalarSecondJet (m+1) :=
  CalderonPatch.smoothSecondJet (hS.sdiff isClosed_singleton)
    (show q ∈ S \ {(y : Y)} from
      ⟨hq,fun he => hqH ((mem_singleton_iff.mp he) ▸ y.property)⟩)
    (fun x => G (x,y)) (hG.harmonic_left hS hg (hHS y.property)).1

theorem native_pointPole_secondJet_span_eq_harmonic_kernel_zero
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
    (Kcap Kobs : Compacts Y)
    (hKcapS : (Kcap : Set Y) ⊆ (S : Set Y))
    (hKobsS : (Kobs : Set Y) ⊆ (S : Set Y))
    (hKobs0 : (Kobs : Set Y) ∈ 𝓝 0)
    (h0Kcap : (0 : Y) ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y)) :
    let hHK := native_metric_green_offDiagonal_harmonic_kernel
      (Nat.succ_pos m) S g hg T hT hSym G hG hToff
    Submodule.span ℝ (range (offDiagonalCompactPoleSecondJet S.isOpen hg hHK
      Kcap hKcapS 0 h0 h0Kcap)) = (CalderonPatch.laplaceOnSecondJet g 0).ker := by
  classical
  dsimp only
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let jet := offDiagonalCompactPoleSecondJet S.isOpen hg hHK Kcap hKcapS 0 h0 h0Kcap
  let R := Submodule.span ℝ (range jet)
  obtain ⟨J,hJ,hRange⟩ := exists_native_metric_cap_full_secondJet_range
    hn S g hg T hT hSym G hG hToff hConn h0
    Kcap Kobs hKcapS hKobsS hKobs0 h0Kcap hV hVne hVKcap
  have hAnnihilate (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
      (hD : ∀ y : Kcap, D (jet y) = 0) (f : 𝓓_{Kcap}(Y,ℝ)) :
      D (J f) = 0 := by
    have h0f : (0 : Y) ∉ tsupport (f : Y → ℝ) :=
      fun h => h0Kcap (f.tsupport_subset h)
    obtain ⟨_hI,hPair⟩ := native_metric_source_secondJet_integral_off_support
      S g hg T hT hSym G hG hToff Kcap hKcapS 0 h0 f h0f D
    calc
      D (J f) = ∫ y, (chartVolume g y*f y) *
          offDiagonalParameterJet S.isOpen hg hHK 0 h0 D y := by
        rw [hJ]
        exact hPair
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with y
        change (chartVolume g y*f y) *
          offDiagonalParameterJet S.isOpen hg hHK 0 h0 D y = (0 : ℝ)
        by_cases hyK : y ∈ (Kcap : Set Y)
        · have hyP : y ≠ 0 := fun he => h0Kcap (he ▸ hyK)
          have hy : y ∈ (S : Set Y) \ {0} :=
            ⟨hKcapS hyK,fun he => hyP (mem_singleton_iff.mp he)⟩
          have hPy : (0 : Y) ∈ (S : Set Y) \ {y} :=
            ⟨h0,fun he => hyP (mem_singleton_iff.mp he).symm⟩
          have hSymNear : (fun x => G (y,x)) =ᶠ[𝓝 0] (fun x => G (x,y)) := by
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
          have hz : offDiagonalParameterJet S.isOpen hg hHK 0 h0 D y = 0 := by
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
    change CalderonPatch.laplaceOnSecondJet g 0
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hHK.harmonic_left S.isOpen hg (hKcapS y.property)).2 0
      ⟨h0,fun he => h0Kcap ((mem_singleton_iff.mp he) ▸ y.property)⟩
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
