module

public import FirstLogCappedChartPositionBounds
public import FirstLogCappedChartRelativeTensor
public import CappedChartNormalStructure
public import CappedChartStructuralBounds
public import NormalSkewMatrix

/-! Uniform first-log actual finite normal structure. BOTH true attained physical annuli and the original sigma remain explicit. Coefficient and position-load constants precede all smooth logs from pointwise J0/J1; no outside budget or Hessian. Attributed actual tensor/normal-skew algebra from CappedChartNormalStructure; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_chart_relative_normal_structure {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ≤1) :
    ∃ α Λ C : ℝ,0 < α ∧ 0≤Λ ∧ 0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L : ℝ,0 < μ → μ≤N → 0 < ε → 1≤L →
      ∀ y ∈ K,|b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 →
      ∀ z r : EuclideanSpace ℝ (Fin n),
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
  obtain ⟨α,Λ,hα,hΛ,hTensor⟩ :=
    exists_first_log_uniform_capped_chart_relative_tensor_bounds E
      (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt
      J0 p θ N hp hθ hθ1
  obtain ⟨C,hC,hPosition⟩ :=
    exists_first_log_uniform_capped_chart_relative_position_bound E hE hEi K hK hKt
      J0 J1 hJ1 p θ N hp hθ hθ1
  refine ⟨α,Λ,C,hα,hΛ,hC,?_⟩
  intro b hb μ ε L hμ hμN hε hL y hy hb0 hb1 z r hzl hzu hrl hru A B σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hAt,hAp⟩ := hTensor b μ ε L hμ hμN hε hL y hy hb0 z hzl hzu
  obtain ⟨hBt,hBp⟩ := hTensor b μ ε L hμ hμN hε hL y hy hb0 r hrl hru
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
    · have hnorm := hPosition b hb μ ε L hμ hμN hε hL y hy hb0 hb1 z hzl hzu (EuclideanSpace.single l 1)
      have hh := (PiLp.norm_apply_le _ i).trans hnorm
      simpa only [Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using hh
    · have hnorm := hPosition b hb μ ε L hμ hμN hε hL y hy hb0 hb1 r hrl hru (EuclideanSpace.single l 1)
      have hh := (PiLp.norm_apply_le _ i).trans hnorm
      simpa only [Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using hh

end WeightedCalderon.CriticalRegularity
