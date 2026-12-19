module
public import NativeMetricGreenDistanceBounds
public import AnnularGreenSharpDerivativeBounds
/-! Sharp distance-dependent ordinary derivatives of the ORIGINAL native scalar Green function. The metric is smooth only on its actual open domain; the global SPD germ is derived internally. No uniform jet, Green source, density or regularity certificate. Codex AI; actual native/annular/Mathlib proofs retain attribution. No n=2 logarithmic estimate is claimed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory Metric Filter CalderonN
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreen_exists_sharp_derivative_bounds_all_orders
    (hn : 3 ≤ m+1)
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

    (h0 : (0 : Y) ∈ (S : Set Y))
    :
    ∃ ρ : ℝ,0<ρ ∧ closedBall (0 : Y) ρ ⊆ (S : Set Y) ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ∀ x∈closedBall (0 : Y) ρ,∀ y∈closedBall (0 : Y) ρ,x≠y →
          ∀ k≤j,‖iteratedFDeriv ℝ k G (x,y)‖≤C/dist x y^(((m+1)-2)+k) := by
  obtain ⟨U,g',hU,h0U,hUS,hg',hEq,hAnn⟩ :=
    nativeMetricGreen_exists_global_annular_metric_germ
      hn S g hg T hT hSym G hG hToff h0
  obtain ⟨ρ,hρ,hBall,hAll⟩ :=
    WeightedCalderon.GreenSource.exists_Green_sharp_derivative_bounds_all_orders
      hn hU h0U hg' hAnn
  exact ⟨ρ,hρ,fun _ hx => hUS (hBall hx),hAll⟩


theorem nativeMetricGreen_exists_sharp_derivative_bounds
    (hn : 3 ≤ m+1)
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

    (h0 : (0 : Y) ∈ (S : Set Y))
    (j : ℕ) :
    ∃ ρ C : ℝ,0<ρ ∧ 0≤C ∧ closedBall (0 : Y) ρ ⊆ (S : Set Y) ∧
      ∀ x∈closedBall (0 : Y) ρ,∀ y∈closedBall (0 : Y) ρ,x≠y →
        ∀ k≤j,‖iteratedFDeriv ℝ k G (x,y)‖≤C/dist x y^(((m+1)-2)+k) := by
  obtain ⟨U,g',hU,h0U,hUS,hg',hEq,hAnn⟩ :=
    nativeMetricGreen_exists_global_annular_metric_germ
      hn S g hg T hT hSym G hG hToff h0
  obtain ⟨ρ,C,hρ,hC,hBall,hBound⟩ :=
    WeightedCalderon.GreenSource.exists_Green_sharp_derivative_bounds
      hn hU h0U hg' hAnn j
  exact ⟨ρ,C,hρ,hC,fun _ hx => hUS (hBall hx),hBound⟩

end WeightedCalderon.DistributionRegularity
