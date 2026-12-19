module

public import CoordinateFluxPrimitive

/-! Actual regularization-uniform reference-flux primitive on every normal line.
The genuine curved capped tensor condition number is selected before
the weight, epsilon/L, state and interval. Actual state Frechet calculus
and the real FTC give the integral of the FULL tensor norm bounded by
the actual normal flux increment. This holds for every real p>1 through
the singular zero level. No primitive or numerical integral estimate is
assumed; the actual capped flux/tensor formulas are used literally.
It is a primitive estimate, not the numerical negative-test energy or
boundary closure theorem. Reuse attributed actual condition-number,
fixed-position derivative and Mathlib C1/FTC proofs.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_flux_coordinate_primitive {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ (logWeight : EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ ε L : ℝ,0<ε → 0<L → ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),∀ k : Fin n,
      ∀ a b : ℝ,a≤b →
      (∫ t in a..b,‖cappedChartStateTensor E p ε L logWeight y (z+t • EuclideanSpace.single k 1)‖)≤
        C*(cappedUnshiftedChartFlux E p ε L logWeight (y,z+b • EuclideanSpace.single k 1) k-
          cappedUnshiftedChartFlux E p ε L logWeight (y,z+a • EuclideanSpace.single k 1) k) := by
  obtain ⟨C,hC,hCondition⟩ := exists_actual_capped_chart_tensor_coordinate_condition E hE hEi K hK hKt p hp
  refine ⟨C,hC,?_⟩
  intro logWeight ε L hε hL y hy z k a b hab
  let M := chartGradientMap E y
  let S : ℝ := Real.exp (logWeight (E.symm y))*inverseChartJacobianWeight E y
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q => cappedUnshiftedChartFlux E p ε L logWeight (y,q)
  have hs : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) =>
      S • M.adjoint (cappedRegularizedFlux p 1 ε L (M q))) :=
    (M.adjoint.contDiff.comp ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).comp M.contDiff)).const_smul S
  have hs1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) =>
      S • M.adjoint (cappedRegularizedFlux p 1 ε L (M q))) := hs.of_le (by simp)
  have hF : ContDiff ℝ 1 F := by
    simpa only [F,M,S,cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,
      add_zero,smul_smul] using! hs1
  have hD (q : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ F q=cappedChartStateTensor E p ε L logWeight y q :=
    (hasFDerivAt_capped_chart_fixed_position E p ε L hε hL logWeight y q).fderiv
  have hh := integral_norm_fderiv_coordinate_le_flux_difference F hF z k a b C hab
    (fun t => by
      rw [hD]
      exact (hCondition logWeight ε L hε hL y hy (z+t • EuclideanSpace.single k 1) k).2)
  simpa only [hD,F] using hh

end WeightedCalderon.CriticalRegularity
