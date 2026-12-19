module
public import SmoothMetricExtension
public import AnnularGreenRestriction
public import AnnularGreenDistanceBound

/-! Genuine n>=3 distance bounds from ORIGINAL native Green data and a metric
smooth only on its actual open domain. A global SPD metric germ is constructed
internally. Reuse: accepted native annular law, constructed smooth SPD extension
and attributed OpenAICalderon distance/source estimates (BSD-3-Clause), with
Mathlib proof-producing order/power calculus (Apache-2.0). Codex AI.
No n=2 logarithmic or all-order derivative claim is made by this module. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace MeasureTheory Metric Filter CalderonN
open WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem nativeMetricGreen_exists_global_annular_metric_germ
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

    (h0 : (0 : Y) ∈ (S : Set Y)) :
    ∃ (U : Set Y) (g' : MetricField (m+1)),
      IsOpen U ∧ (0 : Y) ∈ U ∧ U ⊆ (S : Set Y) ∧ SmoothMetric univ g' ∧
      EqOn g' g U ∧ AnnularGreenGerm U g' G := by
  obtain ⟨U,g',hU,h0U,hUS,hg',hEq⟩ :=
    exists_global_smoothMetric_of_local (S : Set Y) S.isOpen g hg 0 h0
  have hAnn := AnnularGreenGerm.of_native (Nat.succ_pos m)
    S g hg T hT hSym G hG hToff
  exact ⟨U,g',hU,h0U,hUS,hg',hEq,
    hAnn.restrict_congr_metric S.isOpen hU hUS hg (fun _ hx => (hEq hx).symm)⟩


theorem nativeMetricGreen_exists_distance_bound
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

    (h0 : (0 : Y) ∈ (S : Set Y)) :
    ∃ ρ C : ℝ,0<ρ ∧ 0≤C ∧ closedBall (0 : Y) ρ ⊆ (S : Set Y) ∧
      ∀ x ∈ closedBall (0 : Y) ρ, ∀ y ∈ closedBall (0 : Y) ρ,
        x≠y → |G (x,y)| ≤ C*dist x y^(2-((m+1 : ℕ) : ℝ)) := by
  obtain ⟨U,g',hU,h0U,hUS,hg',hEq,hAnn⟩ :=
    nativeMetricGreen_exists_global_annular_metric_germ
      hn S g hg T hT hSym G hG hToff h0
  obtain ⟨r,C,hr,hC,hBound⟩ :=
    WeightedCalderon.GreenSource.exists_Green_distance_bound hn hU h0U hg' hAnn
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨min r (R/2),C,lt_min hr (by positivity),hC,?_,?_⟩
  · intro x hx
    apply hUS
    apply hBall
    rw [mem_ball_zero_iff]
    have hb : ‖x‖ ≤ min r (R/2) := mem_closedBall_zero_iff.mp hx
    exact (hb.trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  · intro x hx y hy hxy
    exact hBound x
      (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans (min_le_left _ _)))
      y (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans (min_le_left _ _))) hxy


theorem nativeMetricGreen_exists_eventually_dilated_distance_bound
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

    (h0 : (0 : Y) ∈ (S : Set Y)) :
    ∃ C : ℝ,0≤C ∧ ∀ B : ℝ,∀ᶠ lam in 𝓝 (0 : ℝ),0<lam →
      ∀ x ∈ closedBall (0 : Y) B, ∀ y ∈ closedBall (0 : Y) B,
        x≠y → |dilatedGreen G lam (x,y)| ≤ C*dist x y^(2-((m+1 : ℕ) : ℝ)) := by
  obtain ⟨ρ,C,hρ,hC,hBall,hBound⟩ :=
    nativeMetricGreen_exists_distance_bound hn S g hg T hT hSym G hG hToff h0
  exact ⟨C,hC,eventually_dilatedGreen_distance_bound hn hρ hBound⟩

end WeightedCalderon.DistributionRegularity
