module

public import NativeCommonHarmonicHessianFrame
public import SourceClosureJets
public import PairedSmoothCharts

/-! The two genuine native Green finite-pole families have equal values, first derivatives and Hessians at the closure contact of their OPEN matching region. This is derived from actual smooth harmonicity and germ locality, and fills the frontier-jet step in the paired-coordinate corollary. No equality of second-side jets is assumed. Codex AI reuses its checked native frame and root's checked SourceClosureJets with authorship disclosed. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_native_common_harmonic_hessian_frame_with_contact_jets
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
    {W U : Set Y} (hW : IsOpen W) (h0W : (0 : Y) ∈ closure W)
    (hWS : W ⊆ (S : Set Y))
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
          H.transpose = H ∧ ((g₁ 0)⁻¹ * H).trace = 0) ∧
      (∀ i,
        finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i) 0 =
          finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i) 0 ∧
        fderiv ℝ (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0 =
          fderiv ℝ (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) 0 ∧
        hessian (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0 =
          hessian (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) 0) := by
  obtain ⟨k,a,ℓ,b,V,hV,h0V,ha,hVS,hAvoid,hH₁,hH₂,hEq,hLI,hSpan⟩ :=
    exists_nativeGreen_common_harmonic_hessian_frame_zero hn
      S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
      g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂
      hConn h0 hWS hCoord₁ hGreen hU hUne hUW h0U
  have h0WV : (0 : Y) ∈ closure (W ∩ V) :=
    sourceContact_mem_closure_inter h0W (hV.mem_nhds h0V)
  refine ⟨k,a,ℓ,b,V,hV,h0V,ha,hVS,hAvoid,hH₁,hH₂,hEq,hLI,hSpan,?_⟩
  intro i
  have hJet := smoothSecondJet_eq_at_closure_of_smooth_eqOn
    hV (hW.inter hV) (hH₁ i).1 (hH₂ i).1 h0V h0WV (hEq i)
  refine ⟨eq_at_closure_of_continuousAt_eqOn h0WV
    ((hH₁ i).1.continuousOn.continuousAt (hV.mem_nhds h0V))
    ((hH₂ i).1.continuousOn.continuousAt (hV.mem_nhds h0V)) (hEq i),
    fderiv_eq_at_closure_of_smooth_eqOn hV (hW.inter hV)
      (hH₁ i).1 (hH₂ i).1 h0V h0WV (hEq i),?_⟩
  exact congrArg (fun w : CalderonPatch.ScalarSecondJet (m+1) => w.2.2.val) hJet

end WeightedCalderon.DistributionRegularity
end
