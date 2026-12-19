module

public import NativeFiniteGreenPoleRange
public import SourceChartSecondJetRange
public import NativeMetricGreenOffDiagonalPotential
public import NativeMetricGreenHarmonic
public import OffDiagonalJetPairingSupport

/-! Constructed SAME finite literal native Green poles and SAME coefficients give paired harmonic functions, matching on W and with full independent trace-free Hessian span at coordinate 0 in original common harmonic coordinates. Both original native Green distribution data are explicit and actual source range is derived, with no column L1/GreenGerm/frame premise. AI assembly Codex AI adapts root BareGreenCommonHarmonicHessianFrame, whose authorship is disclosed; accepted sourceSecondJet/Hessian algebra, Mathlib Apache-2.0 and pinned OpenAICalderon BSD-3-Clause reused. This frame does not by itself remove every downstream GreenGerm premise of the local metric-continuation port. -/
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


theorem exists_nativeGreen_common_harmonic_hessian_frame_zero
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g₁ : MetricField (m+1)) (hg₁ : SmoothMetric (S : Set Y) g₁)
    (T₁ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₁ hg₁ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₁ x ∂volume.restrict (S : Set Y))
    (hSym₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₁ Ψ = T₁ (nativeProductTestSwap S S Ψ))
    (G₁ : Y × Y → ℝ) (hG₁ : ContDiffOn ℝ ∞ G₁ (OffDiagonal (S : Set Y)))
    (hToff₁ : T₁.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₁ z.1*G₁ z*chartVolume g₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (g₂ : MetricField (m+1)) (hg₂ : SmoothMetric (S : Set Y) g₂)
    (T₂ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₂ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₂ hg₂ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₂ x ∂volume.restrict (S : Set Y))
    (hSym₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₂ Ψ = T₂ (nativeProductTestSwap S S Ψ))
    (G₂ : Y × Y → ℝ) (hG₂ : ContDiffOn ℝ ∞ G₂ (OffDiagonal (S : Set Y)))
    (hToff₂ : T₂.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₂ z.1*G₂ z*chartVolume g₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y)) (h0 : (0 : Y) ∈ (S : Set Y))
    {W U : Set Y} (hWS : W ⊆ (S : Set Y))
    (hCoord₁ : HarmonicCoordinates (S : Set Y) g₁)
    (hGreen : EqOn G₁ G₂ (OffDiagonal W))
    (hU : IsOpen U) (hUne : U.Nonempty) (hUW : U ⊆ W) (h0U : (0 : Y) ∉ U) :
    ∃ (k : ℕ) (a : Fin k → U) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ)) (V : Set Y),
      IsOpen V ∧ (0 : Y) ∈ V ∧ Function.Injective a ∧ V ⊆ (S : Set Y) ∧
      (∀ x ∈ V,∀ i,x ≠ (a i : Y)) ∧
      (∀ i,Harmonic V g₁
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))) ∧
      (∀ i,Harmonic V g₂
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i))) ∧
      (∀ i,EqOn
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) (W ∩ V)) ∧
      LinearIndependent ℝ (fun i => hessian
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0) ∧
      (∀ H : Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => hessian
          (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0) ↔
          H.transpose = H ∧ ((g₁ 0)⁻¹ * H).trace = 0) := by
  classical
  have hUS := hUW.trans hWS
  obtain ⟨k,a,V,hV,h0V,hu₁,ha,hVS,hAvoid,hH₁,hRange⟩ :=
    exists_native_finite_pole_family_with_full_secondJet_range_zero
      hn S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁ hConn h0 hU hUne hUS h0U
  let u₁ := finiteScalarFamily (fun i x => G₁ (x,(a i : Y)))
  let u₂ := finiteScalarFamily (fun i x => G₂ (x,(a i : Y)))
  let hHK₂ := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂
  have hH₂ : ∀ d : Fin k → ℝ,Harmonic V g₂ (u₂ d) :=
    offDiagonal_finite_green_pole_family_harmonic S.isOpen hV hVS hg₂ hHK₂
      (fun i => (a i : Y)) (fun i => hUS (a i).property) hAvoid
  have hCoordV₁ : HarmonicCoordinates V g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hVS,fun x hx => (hCoord₁ i).2 x (hVS hx)⟩
  have hSpan := CalderonPatch.hessianSpan_of_harmonicJetRange
    hV h0V hCoordV₁ u₁ hu₁ hRange
  obtain ⟨ℓ,b,hLI,hFinite⟩ :=
    exists_finite_hessian_basis_of_span g₁ (fun d => u₁ d) 0 hSpan
  have hEq (d : Fin k → ℝ) : EqOn (u₁ d) (u₂ d) (W ∩ V) := by
    intro x hx
    change (∑ i,d i*G₁ (x,(a i : Y))) = ∑ i,d i*G₂ (x,(a i : Y))
    apply Finset.sum_congr rfl
    intro i _
    rw [hGreen ⟨hx.1,hUW (a i).property,hAvoid x hx.2 i⟩]
  exact ⟨k,a,ℓ,b,V,hV,h0V,ha,hVS,hAvoid,
    fun i => hH₁ (b i),fun i => hH₂ (b i),fun i => hEq (b i),hLI,hFinite⟩

end WeightedCalderon.DistributionRegularity
end
