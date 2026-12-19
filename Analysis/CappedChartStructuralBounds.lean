module

public import ChartMatrixBounds
public import CappedNormalizedMatrix

/-! Actual constitutive-scale bounds for the true capped Piola coefficients.
Uniform constants are selected BEFORE amplitude, original regularization
parameters, native matrix and state. Only the literal equality of the
physical entries to DJcap(q) and the displayed attained annulus are used.
The original constitutive scale (epsilon+mu^2)^((p-2)/2) remains explicit.
No absolute ellipticity at zero, gradient band, active-set PDE or desired
coefficient budget is assumed. The finite coordinate identity reuses
PDEAtlas Team Apache-2.0 sum_jacobianMatrix_mul and the already checked
normalized tensor relative bounds. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set PDE.Analysis SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_capped_jacobian_principal_energy {n : ℕ}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (q : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    principalEnergy (jacobianMatrix (cappedRegularizedFlux p 1 ε L) q) ξ =
      ⟪cappedRegularizedTensor p 1 ε L q (WithLp.toLp 2 ξ),WithLp.toLp 2 ξ⟫_ℝ := by
  have hd := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL q
  symm
  rw [← hd.fderiv,PiLp.inner_apply]
  unfold principalEnergy
  apply Finset.sum_congr rfl
  intro i hi
  rw [← PDE.Elliptic.Regularity.Quasilinear.sum_jacobianMatrix_mul hd.differentiableAt (WithLp.toLp 2 ξ) i]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,PiLp.toLp_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj => by ring)

 theorem exists_actual_capped_jacobian_relative_principal_bounds {n : ℕ}
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α Λ : ℝ,0 < α ∧ 0 ≤ Λ ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ q : EuclideanSpace ℝ (Fin n),θ*μ ≤ ‖q‖ → ‖q‖ ≤ μ →
        MatrixEllipticLowerBound (jacobianMatrix (cappedRegularizedFlux p 1 ε L) q)
          (α*((ε+μ^2)^((p-2)/2))) ∧
        ∀ i j : Fin n,|jacobianMatrix (cappedRegularizedFlux p 1 ε L) q i j| ≤
          Λ*((ε+μ^2)^((p-2)/2)) := by
  obtain ⟨α,Λ,hα,hΛ,hlevel⟩ :=
    exists_uniform_normalized_capped_tensor_relative_level_bounds
      (E := EuclideanSpace ℝ (Fin n)) p θ N hp hθ hθ1
  refine ⟨α,Λ,hα,hΛ,?_⟩
  intro μ ε L hμ hμN hε hL q hlow hhigh
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  let T := cappedRegularizedTensor p 1 ε L q
  obtain ⟨ht,hlower⟩ := hlevel μ ε L hμ hμN hε hL q hlow hhigh
  have hT : ‖T‖ ≤ Λ*σ := by
    change ‖σ⁻¹ • T‖ ≤ Λ at ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)] at ht
    have hh : ‖T‖/σ ≤ Λ := by simpa only [div_eq_mul_inv,mul_comm] using ht
    exact (div_le_iff₀ hσ).mp hh
  constructor
  · intro ξ
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
    have hpos := hlower z
    change α*‖z‖^2 ≤ ⟪σ⁻¹ • T z,z⟫_ℝ at hpos
    rw [real_inner_smul_left] at hpos
    have hh : α*‖z‖^2 ≤ ⟪T z,z⟫_ℝ/σ := by
      simpa only [div_eq_mul_inv,mul_comm] using hpos
    have hn := (le_div_iff₀ hσ).mp hh
    change (α*σ)*(∑ i : Fin n,ξ i*ξ i) ≤ _
    rw [actual_capped_jacobian_principal_energy p ε L hε hLp q ξ]
    have hz : ‖z‖^2=∑ i : Fin n,ξ i*ξ i := by
      simpa only [z,PiLp.toLp_apply,pow_two] using EuclideanSpace.real_norm_sq_eq z
    rw [hz] at hn
    dsimp only [T,z] at hn
    nlinarith only [hn]
  · intro i j
    have hd := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hLp q
    rw [jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv]
    have hi : |(T (EuclideanSpace.single j 1)) i| ≤ ‖T (EuclideanSpace.single j 1)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i
    have hj : ‖T (EuclideanSpace.single j 1)‖ ≤ ‖T‖ := by
      simpa only [PiLp.norm_single,norm_one,mul_one] using T.le_opNorm (EuclideanSpace.single j 1)
    exact hi.trans (hj.trans hT)

 theorem exists_actual_compact_capped_Piola_relative_bounds {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hInv : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ α C : ℝ,0 < α ∧ 0 < C ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        (B : Fin n → Fin n → DerivLp n ∞ Ω)
        (q : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)),y ∈ K →
        θ*μ ≤ ‖q‖ → ‖q‖ ≤ μ →
        (∀ i j : Fin n,B i j (E.symm y)=jacobianMatrix (cappedRegularizedFlux p 1 ε L) q i j) →
        MatrixEllipticLowerBound (physicalPiolaMatrix E B y) (α*((ε+μ^2)^((p-2)/2))) ∧
        ∀ i j : Fin n,|physicalPiolaMatrix E B y i j| ≤ C*((ε+μ^2)^((p-2)/2)) := by
  obtain ⟨κ,M,hκ,hM,hgeom⟩ := exists_actual_compact_chart_matrix_budgets E hE hInv K hK hKt
  obtain ⟨α,Λ,hα,hΛ,hcap⟩ :=
    exists_actual_capped_jacobian_relative_principal_bounds (n := n) p θ N hp hθ hθ1
  let C : ℝ := 1+M*Λ
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨κ*α,C,mul_pos hκ hα,hC,?_⟩
  intro μ ε L hμ hμN hε hL Ω B q y hy hlow hhigh hB
  have hσ : 0 < (ε+μ^2)^((p-2)/2) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hcoer,hentry⟩ := hcap μ ε L hμ hμN hε hL q hlow hhigh
  have heq : (fun i j => B i j (E.symm y))=jacobianMatrix (cappedRegularizedFlux p 1 ε L) q :=
    funext fun i => funext fun j => hB i j
  have hBcoer : MatrixEllipticLowerBound (fun i j => B i j (E.symm y))
      (α*((ε+μ^2)^((p-2)/2))) := by rw [heq];exact hcoer
  have hBentry : ∀ i j : Fin n,|B i j (E.symm y)| ≤ Λ*((ε+μ^2)^((p-2)/2)) := by
    intro i j
    rw [hB i j]
    exact hentry i j
  obtain ⟨hLC,hUC⟩ := hgeom B (α*((ε+μ^2)^((p-2)/2))) (Λ*((ε+μ^2)^((p-2)/2)))
    (mul_nonneg hα.le hσ.le) (mul_nonneg hΛ hσ.le) y hy hBcoer hBentry
  constructor
  · simpa only [mul_assoc] using hLC
  · intro i j
    have hm : M*Λ ≤ C := by dsimp [C];linarith
    exact (hUC i j).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm hσ.le)

end WeightedCalderon.CriticalRegularity
