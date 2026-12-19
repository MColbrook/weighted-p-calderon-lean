module

public import CappedChartPositionBounds
public import CappedChartStructuralBounds
public import NormalSkewMatrix

/-! Actual finite-coordinate structural budget for the true normal system.
Finite reconstruction identifies the real principal energy of any
continuous linear tensor. The true weighted chart tensor/position jets
then give main/reference entry bounds and the exact nonsymmetric skew
coercivity, with constants before every amplitude/cap/state. The actual
physical annulus remains explicit. No coefficient or PDE certificate is
inserted. Reuse attributed exact finite CLM reconstruction, actual
relative tensor/position estimates and proved skew cancellation.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem actual_linearMap_coordinate_energy {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    principalEnergy (fun i j => (T (EuclideanSpace.single j 1)) i) ξ=
      ⟪T (WithLp.toLp 2 ξ),WithLp.toLp 2 ξ⟫_ℝ := by
  symm
  rw [PiLp.inner_apply]
  unfold principalEnergy
  apply Finset.sum_congr rfl
  intro i hi
  rw [actual_linearMap_coordinate T (WithLp.toLp 2 ξ) i]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,PiLp.toLp_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem coordinate_bounds_of_relative_tensor {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (α Λ σ : ℝ) (hσ : 0 < σ)
    (hT : ‖σ⁻¹ • T‖≤Λ)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin n),α*‖v‖^2≤⟪(σ⁻¹ • T) v,v⟫_ℝ) :
    MatrixEllipticLowerBound (fun i j => (T (EuclideanSpace.single j 1)) i) (α*σ) ∧
      ∀ i j : Fin n,|(T (EuclideanSpace.single j 1)) i|≤Λ*σ := by
  have hn : ‖T‖≤Λ*σ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)] at hT
    have hh : ‖T‖/σ≤Λ := by simpa only [div_eq_mul_inv,mul_comm] using hT
    exact (div_le_iff₀ hσ).mp hh
  constructor
  · intro ξ
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
    have hp := hpos z
    rw [ContinuousLinearMap.smul_apply,real_inner_smul_left] at hp
    have hh : α*‖z‖^2≤⟪T z,z⟫_ℝ/σ := by
      simpa only [div_eq_mul_inv,mul_comm] using hp
    have hh' := (le_div_iff₀ hσ).mp hh
    change (α*σ)*(∑ i : Fin n,ξ i*ξ i)≤_
    rw [actual_linearMap_coordinate_energy]
    have hz : ‖z‖^2=∑ i : Fin n,ξ i*ξ i := by
      simpa only [z,PiLp.toLp_apply,pow_two] using EuclideanSpace.real_norm_sq_eq z
    rw [hz] at hh'
    dsimp only [z] at hh'
    nlinarith only [hh']
  · intro i j
    have hi : |(T (EuclideanSpace.single j 1)) i|≤‖T (EuclideanSpace.single j 1)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i
    have hj : ‖T (EuclideanSpace.single j 1)‖≤‖T‖ := by
      simpa only [PiLp.norm_single,norm_one,mul_one] using T.le_opNorm (EuclideanSpace.single j 1)
    exact hi.trans (hj.trans hn)

theorem exists_actual_capped_chart_relative_normal_structure {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ≤1) :
    ∃ α Λ C : ℝ,0 < α ∧ 0≤Λ ∧ 0 < C ∧
      ∀ μ ε L : ℝ,0 < μ → μ≤N → 0 < ε → 1≤L →
      ∀ y ∈ K,∀ z r : EuclideanSpace ℝ (Fin n),
        θ*μ≤‖chartGradientMap E y z‖ → ‖chartGradientMap E y z‖≤μ →
        θ*μ≤‖chartGradientMap E y r‖ → ‖chartGradientMap E y r‖≤μ →
      let A := fun i j : Fin n => (cappedChartStateTensor E p ε L b y z (EuclideanSpace.single j 1)) i
      let B := fun i j : Fin n => (cappedChartStateTensor E p ε L b y r (EuclideanSpace.single j 1)) i
      let σ : ℝ := (ε+μ^2)^((p-2)/2)
      (∀ i j,|A i j|≤Λ*σ ∧ |B i j|≤Λ*σ) ∧
      ∀ k : Fin n,
        MatrixEllipticLowerBound (normalSkewAdjustedMatrix A (fun i => B i k) k) (α*σ) ∧
        (∀ i j,|normalSkewAdjustedMatrix A (fun i => B i k) k i j|≤(3*Λ)*σ) ∧
        ∀ i l : Fin n,
          |fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (EuclideanSpace.single l 1,0) i|≤C*σ*μ ∧
          |fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,r) (EuclideanSpace.single l 1,0) i|≤C*σ*μ := by
  obtain ⟨α,Λ,hα,hΛ,hTensor⟩ := exists_actual_capped_chart_relative_tensor_bounds E
    (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt b hb.continuous hbc p θ N hp hθ hθ1
  obtain ⟨C,hC,hPosition⟩ := exists_actual_capped_chart_relative_position_bound E hE hEi K hK hKt
    b hb p θ N hp hθ hθ1
  refine ⟨α,Λ,C,hα,hΛ,hC,?_⟩
  intro μ ε L hμ hμN hε hL y hy z r hzl hzu hrl hru A B σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hAt,hAp⟩ := hTensor μ ε L hμ hμN hε hL y hy z hzl hzu
  obtain ⟨hBt,hBp⟩ := hTensor μ ε L hμ hμN hε hL y hy r hrl hru
  obtain ⟨hAell,hAentry⟩ := coordinate_bounds_of_relative_tensor _ α Λ σ hσ hAt hAp
  obtain ⟨hBell,hBentry⟩ := coordinate_bounds_of_relative_tensor _ α Λ σ hσ hBt hBp
  refine ⟨fun i j => ⟨hAentry i j,hBentry i j⟩,?_⟩
  intro k
  refine ⟨?_,?_,?_⟩
  · intro ξ
    have hq := normalSkewAdjustedMatrix_quadratic A (fun i => B i k) k ξ
    have heq : principalEnergy (normalSkewAdjustedMatrix A (fun i => B i k) k) ξ=principalEnergy A ξ := by
      unfold principalEnergy
      convert! hq using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    rw [heq]
    exact hAell ξ
  · intro i j
    have hh := normalSkewAdjustedMatrix_entry_bound A (fun i => B i k) k (Λ*σ) (Λ*σ)
      hAentry (fun i => hBentry i k) (mul_nonneg hΛ hσ.le) i j
    exact hh.trans_eq (by ring)
  · intro i l
    constructor
    · have hnorm := hPosition μ ε L hμ hμN hε hL y hy z hzl hzu (EuclideanSpace.single l 1)
      have hh := (PiLp.norm_apply_le _ i).trans hnorm
      simpa only [Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using hh
    · have hnorm := hPosition μ ε L hμ hμN hε hL y hy r hrl hru (EuclideanSpace.single l 1)
      have hh := (PiLp.norm_apply_le _ i).trans hnorm
      simpa only [Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using hh

end WeightedCalderon.CriticalRegularity
