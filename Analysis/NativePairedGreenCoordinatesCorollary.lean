module

public import NativePairedGreenCoordinatesLocalFrame
public import NativePairedGreenCoordinatesLocal
public import NativeLocalMetricContinuation

/-! Literal source Corollary 5.4 paired Green-coordinate/Hessian statements from the ORIGINAL real native distribution Green hypotheses, source smooth graph known side and true matching metrics/kernels. The common-harmonic version constructs both matching families and their complete equal frontier jets with full first Hessian basis. The arbitrary-coordinate version constructs the same-pole paired harmonic charts, common target, full trace-free Hessian frame, and actual metric/scalar-kernel overlap matching. Pole balls and connected local source domains are derived. These statements assert scalar kernel composition in the new charts, not an unproved native-distribution pushforward law. Codex AI; source finite-pole and root paired IFT/calculus reuse is explicitly attributed in imported proof files. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter Metric
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem native_paired_green_hessian_corollary
    (hn : 3 ≤ m+1)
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
    {W : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    {N : Set Y} (hN : IsOpen N) (h0N : (0 : Y) ∈ N) (hNS : N ⊆ (S : Set Y))
    {Q : Set (CalderonN.X m)} (hQ : IsOpen Q) (h0Q : (0 : CalderonN.X m) ∈ Q)
    (q : CalderonN.X m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hCoord₁ : HarmonicCoordinates (S : Set Y) g₁)
    (hCoord₂ : HarmonicCoordinates (S : Set Y) g₂)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ (q : Y) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : Y) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ)) (V : Set Y),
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
  exact native_local_paired_harmonic_hessian_frame (by omega)
    S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
    g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂ hW hWS
    (containsSmoothSide_of_literal_graph hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown)
    hCoord₁ hGreen

theorem native_paired_green_harmonic_coordinates_corollary
    (hn : 3 ≤ m+1)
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
    {W : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    {N : Set Y} (hN : IsOpen N) (h0N : (0 : Y) ∈ N) (hNS : N ⊆ (S : Set Y))
    {Q : Set (CalderonN.X m)} (hQ : IsOpen Q) (h0Q : (0 : CalderonN.X m) ∈ Q)
    (q : CalderonN.X m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ (q : Y) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : Y) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r)
      (c : Fin (m+1) → (Fin k → ℝ)) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ))
      (e₁ e₂ : OpenPartialHomeomorph Y Y),
      (Function.Injective a ∧ (0 : Y) ∈ e₁.source ∧ (0 : Y) ∈ e₂.source ∧
      e₁.source ⊆ (S : Set Y) ∧ e₂.source ⊆ (S : Set Y) ∧
      (∀ x ∈ e₁.source,∀ i,x ≠ (a i : Y)) ∧
      (∀ x ∈ e₂.source,∀ i,x ≠ (a i : Y)) ∧
      e₁.target = e₂.target ∧ e₁ (0 : Y) = e₂ (0 : Y) ∧
      (∀ x ∈ e₁.source,∀ i,e₁ x i =
        finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (c i) x) ∧
      (∀ x ∈ e₂.source,∀ i,e₂ x i =
        finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) (c i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      CalderonN.SmoothMetric e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.SmoothMetric e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      CalderonN.HarmonicCoordinates e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.HarmonicCoordinates e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₁.target
        (CalderonN.pullbackMetric g₁ e₁.symm)
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₂.target
        (CalderonN.pullbackMetric g₂ e₂.symm)
        (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm)) ∧
      LinearIndependent ℝ (fun i => CalderonN.hessian
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ (0 : Y))) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian
          (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ (0 : Y))) ↔
          H.transpose = H ∧ (((CalderonN.pullbackMetric g₁ e₁.symm) (e₁ (0 : Y)))⁻¹ * H).trace = 0) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ (0 : Y) ∈ closure O ∧
       EqOn e₁.symm e₂.symm O ∧
       ∀ d : Fin k → ℝ,EqOn
         (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)
         (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) O)) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       EqOn (pullbackMetric g₁ e₁.symm) (pullbackMetric g₂ e₂.symm) O ∧
       EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
         (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (OffDiagonal O)) ∧
      (∀ d : Fin k → ℝ,
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y)) ∧
        fderiv ℝ (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          fderiv ℝ (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y)) ∧
        hessian (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          hessian (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y))) := by
  exact native_local_paired_green_harmonic_coordinates (by omega)
    S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
    g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂ hW hWS
    (containsSmoothSide_of_literal_graph hN h0N hNS hQ h0Q q hq hq0 hDq0 hKnown)
    hMetric hGreen

end WeightedCalderon.DistributionRegularity
end
