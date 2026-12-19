module
public import ShiftedChartH2
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivatives
public import PDE.Elliptic.Regularity.Boundary.H2.TangentialDifferenceQuotient
/-! True derivative traces of the constructed nonlinear boundary state.
The real shifted weak PDE constructs H2 and zero trace first. Actual
strong H1 convergence of tangential difference quotients then gives
zero trace of each genuine tangential weak derivative. No continuous
gradient, derivative trace, H2 state or boundary regularity certificate
is supplied to the PDE endpoint. Reuse: PDEAtlas Team Apache-2.0 actual
TangentialDifferenceQuotient proof, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [Fact (0 < n)] {Ω : Set (ℝ^n)}

theorem halfspace_H2_tangential_partial_mem_H10
    (U : WkpSpaceOn n 2 2 (HalfSpace.upper n))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) U ∈
      (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule)
    (k : Fin n) (hk : k ≠ PDE.Common.lastIndex (n := n)) :
    partialDerivCLM k U ∈ (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  simpa only [partialDerivCLM] using tangentialDerivative_mem_H10 U htrace k hk

theorem exists_shifted_chart_H2_with_actual_tangential_zero_trace
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ 2 (fun x ↦ hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y ↦ (hΩ.chart a).symm y))
    (J g : ℝ^n → ℝ^n) (hJ : Differentiable ℝ J) (hg : ContDiff ℝ 1 g)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (θ : ℝ) (hθ : 0 < θ) (hmono : ∀ z w,θ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (η : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hηtarget : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n, |η.toFun y| ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : H¹₀(Ω))
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω),
    (∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i ↦ derivCoordCLM i u x)+g x)-J (g x) =
        WithLp.toLp 2 (fun i ↦ q i x)) →
    (∀ v : H¹₀(Ω),
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫) →
    ∃ V : W^{2,2}(HalfSpace.upper n),
      lowerOrderCLM (k := 1) (m := 2) (by omega) V ∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule ∧
      ((V.val (baseIndex n 2) : ℝ^n → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y ↦ η.toFun y * baseCoordCLM u ((hΩ.chart a).symm y)) ∧
      (∀ k : Fin n,k ≠ PDE.Common.lastIndex (n := n) →
        partialDerivCLM k V ∈ (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule) ∧
      ‖V‖ ≤ M * (‖u‖ + ‖f‖) := by
  obtain ⟨M,hM,hbuild⟩ := exists_shifted_H2_chartCutoff_of_weakEquation
    hΩ a hE hSymm J g hJ hg C L hC hL θ hθ hmono η hηtarget hηbound
  refine ⟨M,hM,?_⟩
  intro u q f hq hweak
  obtain ⟨V,hV0,hVbase,hVnorm⟩ := hbuild u q f hq hweak
  exact ⟨V,hV0,hVbase,fun k hk => halfspace_H2_tangential_partial_mem_H10 V hV0 k hk,hVnorm⟩

end WeightedCalderon.Extension
