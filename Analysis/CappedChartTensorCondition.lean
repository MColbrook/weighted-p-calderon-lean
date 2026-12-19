module

public import ChartNormalAnnulus
public import CappedChartRelativeTensor
public import CappedRelativeTensorNorm

/-! A true global coordinate condition number for the actual curved capped tensor.
One positive constant depends only on p and the genuine compact chart
geometry, BEFORE the weight function, epsilon/L, state and direction.
It bounds the full operator norm by a positive diagonal entry, even
through the singular zero level. The diagonal entry itself retains its
true state/cap dependence: NO uniform absolute ellipticity floor at zero
is inferred. This is the structural input for a genuine reference-flux
primitive, not a negative-energy or boundary-regularity conclusion.
Reuse attributed actual cap-relative quadratic/operator bounds, inverse
germs, compact chart derivatives and exact adjoint tensor identities.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_tensor_coordinate_condition {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ ε L : ℝ,0<ε → 0<L → ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),∀ k : Fin n,
      0<(cappedChartStateTensor E p ε L b y z (EuclideanSpace.single k 1)) k ∧
      ‖cappedChartStateTensor E p ε L b y z‖≤
        C*(cappedChartStateTensor E p ε L b y z (EuclideanSpace.single k 1)) k := by
  obtain ⟨B,D,hB,hD,hgeom⟩ := exists_actual_compact_chart_gradient_two_sided E hE hEi K hK hKt
  let pmin : ℝ := min 1 (p-1)
  let pmax : ℝ := max 1 (p-1)
  have hpmin : 0<pmin := lt_min (by norm_num) (sub_pos.mpr hp)
  have hpmax : 0<pmax := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hBpos : 0<B := one_pos.trans_le hB
  have hDpos : 0<D := one_pos.trans_le hD
  let C : ℝ := D^2*B^2*pmax/pmin
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro b ε L hε hL y hy z k
  let M := chartGradientMap E y
  let q := M z
  let S : ℝ := Real.exp (b (E.symm y))*inverseChartJacobianWeight E y
  let ρ : ℝ := cappedGradientBase ε L q ^ ((p-2)/2)
  let T := cappedChartStateTensor E p ε L b y z
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have hS : 0<S := mul_pos (Real.exp_pos _)
    (inverseChartJacobianWeight_pos_on_target E hE hEi (hKt hy))
  have hρ : 0<ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL q) _
  have hM : ‖M‖≤D := ContinuousLinearMap.opNorm_le_bound _ hDpos.le (fun a => (hgeom y hy a).2)
  have hMa : ‖M.adjoint‖≤D := by rw [LinearIsometryEquiv.norm_map];exact hM
  have hCap : ‖cappedRegularizedTensor p 1 ε L q‖≤ρ*pmax := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hρ.le hpmax.le)
    intro a
    simpa only [one_mul] using capped_tensor_apply_relative_norm_le p 1 ε L hp (by norm_num) hε hL q a
  have hComp : ‖M.adjoint.comp ((cappedRegularizedTensor p 1 ε L q).comp M)‖≤D^2*(ρ*pmax) := by
    calc
      _ ≤ ‖M.adjoint‖*‖(cappedRegularizedTensor p 1 ε L q).comp M‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖M.adjoint‖*(‖cappedRegularizedTensor p 1 ε L q‖*‖M‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ D*((ρ*pmax)*D) :=
        mul_le_mul hMa (mul_le_mul hCap hM (norm_nonneg _) (mul_nonneg hρ.le hpmax.le))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hDpos.le
      _ = _ := by ring
  have hNorm : ‖T‖≤S*D^2*ρ*pmax := by
    change ‖S • M.adjoint.comp ((cappedRegularizedTensor p 1 ε L q).comp M)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left hComp hS.le).trans_eq (by ring)
  have hRange : 1≤B^2*‖M v‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg v) (hgeom y hy v).1 2
    simpa only [v,PiLp.norm_single,norm_one,one_pow,mul_pow] using hh
  have hCapPos : ρ*pmin*‖M v‖^2≤⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [one_mul] using
      (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL q (M v)).1
  have hIdentity : ⟪T v,v⟫_ℝ=S*⟪cappedRegularizedTensor p 1 ε L q (M v),M v⟫_ℝ := by
    simpa only [one_smul] using cappedChartStateTensor_inner E p ε L 1 b y z v
  have hCoord : ⟪T v,v⟫_ℝ=(T v) k := by
    simp only [v,EuclideanSpace.inner_single_right,conj_trivial,one_mul]
  have hEntry : S*ρ*pmin*‖M v‖^2≤(T v) k := by
    rw [← hCoord,hIdentity]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCapPos hS.le
  have hLower : S*ρ*pmin≤B^2*(T v) k := by
    have hh := mul_le_mul_of_nonneg_left hRange (mul_nonneg (mul_nonneg hS.le hρ.le) hpmin.le)
    have hh' : S*ρ*pmin≤B^2*(S*ρ*pmin*‖M v‖^2) := by
      simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_left hEntry (sq_nonneg B))
  have hEntryPos : 0<(T v) k :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hBpos)).mp ((mul_pos (mul_pos hS hρ) hpmin).trans_le hLower)
  have hScaled := mul_le_mul_of_nonneg_left hLower
    (div_nonneg (mul_nonneg (sq_nonneg D) hpmax.le) hpmin.le)
  refine ⟨hEntryPos,?_⟩
  calc
    ‖T‖ ≤ S*D^2*ρ*pmax := hNorm
    _ = (D^2*pmax/pmin)*(S*ρ*pmin) := by field_simp [hpmin.ne'] <;> ring
    _ ≤ (D^2*pmax/pmin)*(B^2*(T v) k) := hScaled
    _ = C*(T v) k := by dsimp only [C];ring

end WeightedCalderon.CriticalRegularity
