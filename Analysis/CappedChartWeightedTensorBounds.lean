module

public import CappedChartTensorCondition

/-! Genuine all-state tensor bounds retaining the ORIGINAL radial weight.
Compact chart inverse geometry and a real compact log-weight value budget
construct positive alpha and finite Lambda BEFORE every cap and state:
alpha*rho(q)|v|^2 <= <T v,v>, and ||T|| <= Lambda*rho(q).
No amplitude annulus and no absolute cap-independent zero-level floor
is asserted. This is the true coercivity for weighted Young absorption.
Reuse attributed actual adjoint tensor, global relative capped bounds
and compact chart geometry. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_weighted_tensor_bounds {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : Continuous b) (hbc : HasCompactSupport b)
    (p : ℝ) (hp : 1<p) :
    ∃ α Λ : ℝ,0<α ∧ 0≤Λ ∧ ∀ ε L : ℝ,0<ε → 0<L →
      ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),
      ‖cappedChartStateTensor E p ε L b y z‖≤
        Λ*(cappedGradientBase ε L (chartGradientMap E y z)^((p-2)/2)) ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        α*(cappedGradientBase ε L (chartGradientMap E y z)^((p-2)/2))*‖v‖^2≤
          ⟪cappedChartStateTensor E p ε L b y z v,v⟫_ℝ := by
  obtain ⟨J0,J1,D0,_κ,hJ0,hJ1,hD0,_hκ,hgeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  obtain ⟨B,hB,hRange⟩ := exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  obtain ⟨B0,hB0⟩ := hb.bounded_above_of_compact_support hbc
  let pmin : ℝ := min 1 (p-1)
  let pmax : ℝ := max 1 (p-1)
  have hpmin : 0<pmin := lt_min one_pos (sub_pos.mpr hp)
  have hpmax : 0<pmax := one_pos.trans_le (le_max_left _ _)
  let c : ℝ := Real.exp (-B0)*J0
  let D : ℝ := Real.exp B0*J1
  have hc : 0<c := mul_pos (Real.exp_pos _) hJ0
  have hD : 0<D := mul_pos (Real.exp_pos _) hJ1
  refine ⟨c*pmin/B^2,D*D0^2*pmax,div_pos (mul_pos hc hpmin) (sq_pos_of_pos hB),
    by positivity,?_⟩
  intro ε L hε hL y hy z
  let M := chartGradientMap E y
  let q := M z
  let ρ : ℝ := cappedGradientBase ε L q ^ ((p-2)/2)
  let S : ℝ := Real.exp (b (E.symm y))*inverseChartJacobianWeight E y
  let T := cappedChartStateTensor E p ε L b y z
  have hρ : 0<ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL q) _
  have hM : ‖M‖≤D0 := by
    change ‖(fderiv ℝ (fun x => E x) (E.symm y)).adjoint‖≤D0
    rw [LinearIsometryEquiv.norm_map]
    exact (hgeom y hy).2.2.1
  have hMa : ‖M.adjoint‖≤D0 := by rw [LinearIsometryEquiv.norm_map];exact hM
  have hbabs : |b (E.symm y)|≤B0 := by simpa only [Real.norm_eq_abs] using hB0 (E.symm y)
  have hwlower : c≤S := mul_le_mul
    (Real.exp_le_exp.mpr (abs_le.mp hbabs).1) (hgeom y hy).1 hJ0.le (Real.exp_pos _).le
  have hwupper : S≤D := mul_le_mul
    (Real.exp_le_exp.mpr ((le_abs_self _).trans hbabs)) (hgeom y hy).2.1
      (inverseChartJacobianWeight_nonneg E y) (Real.exp_pos _).le
  have hS : 0<S := hc.trans_le hwlower
  have hCap : ‖cappedRegularizedTensor p 1 ε L q‖≤ρ*pmax := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hρ.le hpmax.le)
    intro a
    simpa only [one_mul] using capped_tensor_apply_relative_norm_le p 1 ε L hp (by norm_num) hε hL q a
  have hComp : ‖M.adjoint.comp ((cappedRegularizedTensor p 1 ε L q).comp M)‖≤D0^2*(ρ*pmax) := by
    calc
      _ ≤ ‖M.adjoint‖*‖(cappedRegularizedTensor p 1 ε L q).comp M‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖M.adjoint‖*(‖cappedRegularizedTensor p 1 ε L q‖*‖M‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ D0*((ρ*pmax)*D0) :=
        mul_le_mul hMa (mul_le_mul hCap hM (norm_nonneg _) (mul_nonneg hρ.le hpmax.le))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hD0.le
      _ = _ := by ring
  constructor
  · change ‖S • M.adjoint.comp ((cappedRegularizedTensor p 1 ε L q).comp M)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hS]
    exact (mul_le_mul hwupper hComp (norm_nonneg _) hD.le).trans_eq (by ring)
  · intro v
    have hv := pow_le_pow_left₀ (norm_nonneg v) (hRange y hy v) 2
    rw [mul_pow] at hv
    have hvscaled := mul_le_mul_of_nonneg_left hv
      (mul_nonneg (mul_nonneg hc.le hpmin.le) hρ.le)
    have hfirst : (c*pmin/B^2)*ρ*‖v‖^2≤c*ρ*pmin*‖M v‖^2 := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hB)]
      nlinarith only [hvscaled]
    have hcap : ρ*pmin*‖M v‖^2≤
        ⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ := by
      rw [real_inner_comm]
      simpa only [one_mul] using
        (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL q (M v)).1
    have ht0 : 0≤⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ :=
      (by positivity : 0≤ρ*pmin*‖M v‖^2).trans hcap
    have hid : ⟪T v,v⟫_ℝ=S*⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ := by
      simpa only [one_smul] using cappedChartStateTensor_inner E p ε L 1 b y z v
    rw [hid]
    calc
      _ ≤ c*ρ*pmin*‖M v‖^2 := hfirst
      _ = c*(ρ*pmin*‖M v‖^2) := by ring
      _ ≤ S*⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ :=
        mul_le_mul hwlower hcap (by positivity) hS.le

end WeightedCalderon.CriticalRegularity
