module
public import ShiftedChartH2
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.PhysicalRegularity
/-! True physical C2-chart H2 for a genuinely shifted nonlinear equation.
Adapted from PDEAtlas Team Apache-2.0 Chart.PhysicalRegularity at immutable
5667695a5658fd715b2b0066e961f33fe056b258. Actual chart H2 and the genuine
buffered Sobolev pullback give the physical graph, with one constant
before every actual H10 unknown and genuine scalar L2 forcing. No H2
unknown or boundary regularity certificate is assumed. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [Fact (0 < n)] {Ω : Set (ℝ^n)}

theorem exists_shifted_H2_physicalChartCutoff_of_weakEquation
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ 2 (fun x ↦ hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y ↦ (hΩ.chart a).symm y))
    (J g : ℝ^n → ℝ^n) (hJ : Differentiable ℝ J) (hg : ContDiff ℝ 1 g)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (θ : ℝ) (hθ : 0 < θ) (hmono : ∀ z w,θ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hψ : tsupport ψ.toFun ⊆ (hΩ.chart a).source)
    : ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : H¹₀(Ω))
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω),
    (∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i ↦ derivCoordCLM i u x)+g x)-J (g x) =
        WithLp.toLp 2 (fun i ↦ q i x)) →
    (∀ v : H¹₀(Ω),
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫) →
    ∃ W : W^{2,2}(Ω),
      (baseRepresentative W =ᵐ[domainMeasure n Ω]
        fun x ↦ ψ.toFun x * baseCoordCLM u x) ∧ ‖W‖ ≤ M * (‖u‖ + ‖f‖) := by
  have hK : IsCompact ((hΩ.chart a) '' tsupport ψ.toFun) :=
    ψ.hasCompactSupport.image (hΩ.chart_contDiff a).continuous
  have hKt : (hΩ.chart a) '' tsupport ψ.toFun ⊆ (hΩ.chart a).target := by
    rintro y ⟨x, hx, rfl⟩
    exact (hΩ.chart a).map_source (hψ hx)
  obtain ⟨η, hηtarget, hηone, _, hηrange⟩ :=
    _root_.TestFunction.exists_eq_one_on_compact (hΩ.chart a).open_target hK hKt
  obtain ⟨C₁, hC₁, hchart⟩ := exists_shifted_H2_chartCutoff_of_weakEquation
    hΩ a hE hSymm J g hJ hg C L hC hL θ hθ hmono η hηtarget
      (fun y _ ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
  obtain ⟨C₂, hC₂, hphysical⟩ := exists_H2_chartLocalization hΩ a hE ψ η hψ hηone
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, ?_⟩
  intro u q f hq hweak
  obtain ⟨V, htrace, hbase, hVnorm⟩ := hchart u q f hq hweak
  obtain ⟨W, hW, hWnorm⟩ := hphysical (baseCoordCLM u) V htrace hbase
  exact ⟨W, hW, hWnorm.trans
    ((mul_le_mul_of_nonneg_left hVnorm hC₂).trans_eq (mul_assoc _ _ _).symm)⟩

end WeightedCalderon.Extension
