module

public import CappedChartFluxPrimitive
public import CappedRelativeFluxScale

/-! Actual numerical reference-primitive budget at the original constitutive scale.
A true compact logarithmic value bound and actual compact chart geometry
give a scale-linear bound for the literal weighted Piola flux. The real
coordinate-line FTC primitive then bounds the FULL tensor integral by
C*(epsilon+mu^2)^((p-2)/2)*mu whenever both physical endpoint gradients
have norm at most mu. Constants precede every amplitude, original cap,
state, direction and interval; both p ranges are retained. The primitive
may cross zero. No absolute tensor floor at zero, gradient certificate,
numerical quadrature or negative-energy conclusion is inferred.
Reuse attributed actual cap-relative flux bound, compact chart geometry,
coordinate condition number and genuine primitive calculus.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_flux_relative_scale_bound {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : Continuous b) (hbc : HasCompactSupport b)
    (p N : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),‖chartGradientMap E y z‖≤μ →
      ‖cappedUnshiftedChartFlux E p ε L b (y,z)‖≤C*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨J0,J1,D0,κ,hJ0,hJ1,hD0,hκ,hgeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  obtain ⟨B,hB⟩ := hb.bounded_above_of_compact_support hbc
  obtain ⟨Cf,hCf,hFlux⟩ := exists_uniform_capped_flux_relative_scale_bound
    (E := EuclideanSpace ℝ (Fin n)) p N hp
  let S0 : ℝ := Real.exp B*J1
  refine ⟨S0*D0*Cf,by dsimp only [S0];positivity,?_⟩
  intro μ ε L hμ hμN hε hL y hy z hz
  let M := chartGradientMap E y
  let q := M z
  let S : ℝ := Real.exp (b (E.symm y))*inverseChartJacobianWeight E y
  have hS : 0<S := mul_pos (Real.exp_pos _)
    (inverseChartJacobianWeight_pos_on_target E hE hEi (hKt hy))
  have hS0 : 0<S0 := mul_pos (Real.exp_pos _) hJ1
  have hSup : S≤S0 := by
    have hb0 : b (E.symm y)≤B := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB (E.symm y))
    exact mul_le_mul (Real.exp_le_exp.mpr hb0) (hgeom y hy).2.1
      (inverseChartJacobianWeight_nonneg E y) (Real.exp_pos _).le
  have hM : ‖M‖≤D0 := by
    change ‖(fderiv ℝ (fun x => E x) (E.symm y)).adjoint‖≤D0
    rw [LinearIsometryEquiv.norm_map]
    exact (hgeom y hy).2.2.1
  have hMa : ‖M.adjoint‖≤D0 := by rw [LinearIsometryEquiv.norm_map];exact hM
  have hNorm := hFlux μ ε L hμ hμN hε hL q hz
  have hEq : cappedUnshiftedChartFlux E p ε L b (y,z)=
      S • M.adjoint (cappedRegularizedFlux p 1 ε L q) := by
    simp only [cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,add_zero,
      smul_smul,S,M,q]
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_pos hS]
  calc
    _ ≤ S0*(D0*‖cappedRegularizedFlux p 1 ε L q‖) :=
      mul_le_mul hSup
        ((M.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right hMa (norm_nonneg _)))
        (norm_nonneg _) hS0.le
    _ ≤ S0*(D0*(Cf*((ε+μ^2)^((p-2)/2))*μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hD0.le) hS0.le
    _ = _ := by ring

theorem exists_actual_capped_chart_tensor_line_integral_bound {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (weight : EuclideanSpace ℝ (Fin n) → ℝ) (hw : Continuous weight) (hwc : HasCompactSupport weight)
    (p N : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),∀ k : Fin n,∀ a b : ℝ,a≤b →
      ‖chartGradientMap E y (z+a • EuclideanSpace.single k 1)‖≤μ →
      ‖chartGradientMap E y (z+b • EuclideanSpace.single k 1)‖≤μ →
      (∫ t in a..b,‖cappedChartStateTensor E p ε L weight y (z+t • EuclideanSpace.single k 1)‖)≤
        C*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨C1,hC1,hPrim⟩ := exists_actual_capped_chart_flux_coordinate_primitive E hE hEi K hK hKt p hp
  obtain ⟨C2,hC2,hFlux⟩ := exists_actual_capped_chart_flux_relative_scale_bound E hE hEi K hK hKt weight hw hwc p N hp
  refine ⟨2*C1*C2,by positivity,?_⟩
  intro μ ε L hμ hμN hε hL y hy z k a b hab ha hb
  have hI := hPrim weight ε L hε (one_pos.trans_le hL) y hy z k a b hab
  have hFa := hFlux μ ε L hμ hμN hε hL y hy (z+a • EuclideanSpace.single k 1) ha
  have hFb := hFlux μ ε L hμ hμN hε hL y hy (z+b • EuclideanSpace.single k 1) hb
  have hca : |cappedUnshiftedChartFlux E p ε L weight (y,z+a • EuclideanSpace.single k 1) k|≤
      ‖cappedUnshiftedChartFlux E p ε L weight (y,z+a • EuclideanSpace.single k 1)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
      (cappedUnshiftedChartFlux E p ε L weight (y,z+a • EuclideanSpace.single k 1)) k
  have hcb : |cappedUnshiftedChartFlux E p ε L weight (y,z+b • EuclideanSpace.single k 1) k|≤
      ‖cappedUnshiftedChartFlux E p ε L weight (y,z+b • EuclideanSpace.single k 1)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
      (cappedUnshiftedChartFlux E p ε L weight (y,z+b • EuclideanSpace.single k 1)) k
  have hDiff : cappedUnshiftedChartFlux E p ε L weight (y,z+b • EuclideanSpace.single k 1) k-
      cappedUnshiftedChartFlux E p ε L weight (y,z+a • EuclideanSpace.single k 1) k≤
      2*C2*((ε+μ^2)^((p-2)/2))*μ := by
    nlinarith only [hca,hcb,hFa,hFb,
      le_abs_self (cappedUnshiftedChartFlux E p ε L weight (y,z+b • EuclideanSpace.single k 1) k),
      neg_le_abs (cappedUnshiftedChartFlux E p ε L weight (y,z+a • EuclideanSpace.single k 1) k)]
  exact hI.trans ((mul_le_mul_of_nonneg_left hDiff hC1.le).trans_eq (by ring))

end WeightedCalderon.CriticalRegularity
