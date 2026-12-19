module

public import CappedChartStateDerivative
public import ChartGradientRange
public import CompactChartGeometry
public import CappedRelativeLevelCoefficient

/-! True constitutive-relative tensor bounds in a fixed curved chart.
Compact inverse geometry and the actual smooth logarithmic weight choose
ONE positive lower constant and finite upper constant BEFORE every
amplitude, epsilon/L and state. The displayed annulus is for the TRUE
physical gradient map, and the constitutive scale stays explicit. All
p>1 are retained; no singular zero-level lower bound is inferred. This
is actual tensor structure on the attained annulus, before its source
active-set specialization and boundary oscillation assembly.
Reuse attributed actual normalized rational capped tensor bounds,
inverse germs, compact derivatives and Mathlib adjoint operator norms.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem cappedChartStateTensor_smul {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L s : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) :
    s • cappedChartStateTensor E p ε L b y z=
      (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y) •
        (chartGradientMap E y).adjoint.comp
          ((s • cappedRegularizedTensor p 1 ε L (chartGradientMap E y z)).comp (chartGradientMap E y)) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [cappedChartStateTensor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_smul]
  rw [mul_comm s (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y)]

theorem cappedChartStateTensor_inner {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L s : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y z v : EuclideanSpace ℝ (Fin n)) :
    ⟪(s • cappedChartStateTensor E p ε L b y z) v,v⟫_ℝ=
      (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y)*
        ⟪(s • cappedRegularizedTensor p 1 ε L (chartGradientMap E y z))
          (chartGradientMap E y v),chartGradientMap E y v⟫_ℝ := by
  rw [cappedChartStateTensor_smul]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]

theorem exists_actual_capped_chart_relative_tensor_bounds {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : Continuous b) (hbc : HasCompactSupport b)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α Λ : ℝ,0 < α ∧ 0 ≤ Λ ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),
        θ*μ ≤ ‖chartGradientMap E y z‖ → ‖chartGradientMap E y z‖ ≤ μ →
        ‖((ε+μ^2)^((p-2)/2))⁻¹ • cappedChartStateTensor E p ε L b y z‖≤Λ ∧
        ∀ v : EuclideanSpace ℝ (Fin n),α*‖v‖^2≤
          ⟪(((ε+μ^2)^((p-2)/2))⁻¹ • cappedChartStateTensor E p ε L b y z) v,v⟫_ℝ := by
  obtain ⟨J0,J1,D0,_κ,hJ0,hJ1,hD0,_hκ,hgeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  obtain ⟨B,hB,hRange⟩ := exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  obtain ⟨B0,hB0⟩ := hb.bounded_above_of_compact_support hbc
  obtain ⟨α,Λ,hα,hΛ,hlevel⟩ := exists_uniform_normalized_capped_tensor_relative_level_bounds
    (E := EuclideanSpace ℝ (Fin n)) p θ N hp hθ hθ1
  let c : ℝ := Real.exp (-B0)*J0
  let D : ℝ := Real.exp B0*J1
  have hc : 0 < c := mul_pos (Real.exp_pos _) hJ0
  have hD : 0 < D := mul_pos (Real.exp_pos _) hJ1
  refine ⟨c*α/B^2,D*D0^2*Λ,div_pos (mul_pos hc hα) (sq_pos_of_pos hB),by positivity,?_⟩
  intro μ ε L hμ hμN hε hL y hy z hlow hhigh
  let M := chartGradientMap E y
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  let T := σ⁻¹ • cappedRegularizedTensor p 1 ε L (M z)
  obtain ⟨hT,hTpos⟩ := hlevel μ ε L hμ hμN hε hL (M z) hlow hhigh
  change ‖T‖≤Λ at hT
  have hM : ‖M‖≤D0 := by
    change ‖(fderiv ℝ (fun x => E x) (E.symm y)).adjoint‖≤D0
    rw [LinearIsometryEquiv.norm_map]
    exact (hgeom y hy).2.2.1
  have hMa : ‖M.adjoint‖≤D0 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hM
  have hbabs : |b (E.symm y)|≤B0 := by simpa only [Real.norm_eq_abs] using hB0 (E.symm y)
  have hwl : Real.exp (-B0)≤Real.exp (b (E.symm y)) :=
    Real.exp_le_exp.mpr (abs_le.mp hbabs).1
  have hwu : Real.exp (b (E.symm y))≤Real.exp B0 :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hbabs)
  have hwlower : c≤Real.exp (b (E.symm y))*inverseChartJacobianWeight E y :=
    mul_le_mul hwl (hgeom y hy).1 hJ0.le (Real.exp_pos _).le
  have hwupper : Real.exp (b (E.symm y))*inverseChartJacobianWeight E y≤D :=
    mul_le_mul hwu (hgeom y hy).2.1 (inverseChartJacobianWeight_nonneg E y) (Real.exp_pos _).le
  have hw : 0 < Real.exp (b (E.symm y))*inverseChartJacobianWeight E y := hc.trans_le hwlower
  constructor
  · have hcomp : ‖M.adjoint.comp (T.comp M)‖≤D0^2*Λ := by
      calc
        _ ≤ ‖M.adjoint‖*‖T.comp M‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖M.adjoint‖*(‖T‖*‖M‖) := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ D0*(Λ*D0) := mul_le_mul hMa
          (mul_le_mul hT hM (norm_nonneg _) hΛ) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hD0.le
        _ = D0^2*Λ := by ring
    rw [cappedChartStateTensor_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    change (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y)*‖M.adjoint.comp (T.comp M)‖≤D*D0^2*Λ
    exact (mul_le_mul hwupper hcomp (norm_nonneg _) hD.le).trans_eq (by ring)
  · intro v
    have hv := pow_le_pow_left₀ (norm_nonneg v) (hRange y hy v) 2
    rw [mul_pow] at hv
    have hvscaled := mul_le_mul_of_nonneg_left hv (mul_pos hc hα).le
    have hfirst : (c*α/B^2)*‖v‖^2≤c*α*‖M v‖^2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hB)]
      nlinarith only [hvscaled]
    have ht : α*‖M v‖^2≤⟪T (M v),M v⟫_ℝ := hTpos (M v)
    have htzero : 0≤⟪T (M v),M v⟫_ℝ := (by positivity : 0≤α*‖M v‖^2).trans ht
    rw [cappedChartStateTensor_inner]
    change (c*α/B^2)*‖v‖^2≤
      (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y)*⟪T (M v),M v⟫_ℝ
    calc
      _ ≤ c*α*‖M v‖^2 := hfirst
      _ = c*(α*‖M v‖^2) := by ring
      _ ≤ (Real.exp (b (E.symm y))*inverseChartJacobianWeight E y)*⟪T (M v),M v⟫_ℝ :=
        mul_le_mul hwlower ht (by positivity) hw.le

end WeightedCalderon.CriticalRegularity
