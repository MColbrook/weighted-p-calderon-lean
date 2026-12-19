module

public import PDE.Analysis.Operator.StrongMonotonicity.PullbackParameters
public import ShiftedMonotoneFlux

/-! Actual chart pullbacks for genuinely position-dependent centered fluxes.
The extra spatial term is derived from the true parameter variation, with
linear growth in the gradient. This is the structural extension needed
after subtracting a nonconstant smooth Dirichlet datum. No weak PDE,
regularity estimate or H2 conclusion is supplied as a hypothesis.
Reuse: PDEAtlas Team Apache-2.0 adjoint pullback estimates, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.Extension

open PDE.Analysis.Operator
open scoped NNReal InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {X E F : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def positionPullbackFlux (A : X → E → E) (T : X → F →L[ℝ] E)
    (J : X → ℝ) (x : X) (z : F) : F := pullbackFlux (A x) (T x) (J x) z

omit [NormedAddCommGroup X] in
theorem positionPullbackFlux_zero (A : X → E → E)
    (hzero : ∀ x,A x 0=0) (T : X → F →L[ℝ] E) (J : X → ℝ) (x : X) :
    positionPullbackFlux A T J x 0=0 := pullbackFlux_zero (A x) (hzero x) (T x) (J x)

omit [NormedAddCommGroup X] in
theorem positionPullbackFlux_pairing_lower_bound
    (A : X → E → E) {m : ℝ} (hm : 0 ≤ m)
    (hmono : ∀ q z w,m*‖z-w‖*‖z-w‖≤⟪A q z-A q w,z-w⟫_ℝ)
    (T : X → F →L[ℝ] E) (J : X → ℝ) (q : X)
    {c : ℝ} (hc : 0 ≤ c) (hT : ∀ z,c*‖z‖≤‖T q z‖) (hJ : 0 ≤ J q)
    (z w : F) :
    (J q*m*c^2)*‖z-w‖*‖z-w‖≤
      ⟪positionPullbackFlux A T J q z-positionPullbackFlux A T J q w,z-w⟫_ℝ :=
  pullbackFlux_pairing_lower_bound (A q) hm (hmono q) (T q) hc hT hJ z w

theorem norm_positionPullbackFlux_spatial_sub_le
    (A : X → E → E) (C K : ℝ≥0)
    (hA : ∀ x,LipschitzWith C (A x)) (hzero : ∀ x,A x 0=0)
    (hspace : ∀ x y z,‖A y z-A x z‖≤(K : ℝ)*‖y-x‖*‖z‖)
    (T : X → F →L[ℝ] E) (J : X → ℝ) (M B D H : ℝ≥0)
    {x y : X} (hTx : ‖T x‖≤M) (hTy : ‖T y‖≤M) (hJx : |J x|≤B)
    (hTdiff : ‖T y-T x‖≤(D : ℝ)*‖y-x‖)
    (hJdiff : |J y-J x|≤(H : ℝ)*‖y-x‖) (z : F) :
    ‖positionPullbackFlux A T J y z-positionPullbackFlux A T J x z‖≤
      ((H*C*M^2+2*B*C*M*D+B*M^2*K : ℝ≥0) : ℝ)*‖y-x‖*‖z‖ := by
  have hbase := norm_pullbackFlux_sub_le_of_parameter_bounds
    (A y) (hA y) (hzero y) T J M B D H hTx hTy hJx hTdiff hJdiff z
  have hparam : ‖pullbackFlux (A y) (T x) (J x) z-pullbackFlux (A x) (T x) (J x) z‖≤
      ((B*M^2*K : ℝ≥0) : ℝ)*‖y-x‖*‖z‖ := by
    have heq : pullbackFlux (A y) (T x) (J x) z-pullbackFlux (A x) (T x) (J x) z=
        J x • (T x).adjoint (A y (T x z)-A x (T x z)) := by
      simp only [pullbackFlux,← smul_sub,← map_sub]
    rw [heq,norm_smul,Real.norm_eq_abs]
    calc
      _≤|J x| *(‖T x‖*‖A y (T x z)-A x (T x z)‖) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [LinearIsometryEquiv.norm_map] using
          (T x).adjoint.le_opNorm (A y (T x z)-A x (T x z))
      _≤(B : ℝ)*(M*((K : ℝ)*‖y-x‖*‖T x z‖)) := by
        gcongr
        exact hspace x y (T x z)
      _≤(B : ℝ)*(M*((K : ℝ)*‖y-x‖*(M*‖z‖))) := by
        gcongr
        exact ((T x).le_opNorm z).trans (mul_le_mul_of_nonneg_right hTx (norm_nonneg z))
      _=_ := by push_cast;ring
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (pullbackFlux (A y) (T y) (J y) z)
    (pullbackFlux (A y) (T x) (J x) z)
    (pullbackFlux (A x) (T x) (J x) z)
  change ‖pullbackFlux (A y) (T y) (J y) z-pullbackFlux (A x) (T x) (J x) z‖≤_
  exact ht.trans ((add_le_add hbase hparam).trans_eq (by push_cast;ring))

theorem norm_positionPullbackFlux_joint_sub_le
    (A : X → E → E) (C K : ℝ≥0)
    (hA : ∀ x,LipschitzWith C (A x)) (hzero : ∀ x,A x 0=0)
    (hspace : ∀ x y z,‖A y z-A x z‖≤(K : ℝ)*‖y-x‖*‖z‖)
    (T : X → F →L[ℝ] E) (J : X → ℝ) (M B D H : ℝ≥0)
    {x y : X} (hTx : ‖T x‖≤M) (hTy : ‖T y‖≤M)
    (hJx : |J x|≤B) (hJy : |J y|≤B)
    (hTdiff : ‖T y-T x‖≤(D : ℝ)*‖y-x‖)
    (hJdiff : |J y-J x|≤(H : ℝ)*‖y-x‖) (z w : F) :
    ‖positionPullbackFlux A T J y w-positionPullbackFlux A T J x z‖≤
      ((H*C*M^2+2*B*C*M*D+B*M^2*K : ℝ≥0) : ℝ)*‖y-x‖*‖z‖+
        ((B*M^2*C : ℝ≥0) : ℝ)*‖w-z‖ := by
  have hstate : ‖positionPullbackFlux A T J y w-positionPullbackFlux A T J y z‖≤
      ((B*M^2*C : ℝ≥0) : ℝ)*‖w-z‖ := by
    have h := (lipschitzWith_pullbackFlux (A y) (hA y) (T y) (J y)).norm_sub_le w z
    simp only [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs] at h
    apply h.trans
    have hsq : ‖T y‖^2≤(M : ℝ)^2 := by nlinarith [norm_nonneg (T y),M.coe_nonneg]
    push_cast
    gcongr
  have hspace' := norm_positionPullbackFlux_spatial_sub_le A C K hA hzero hspace
    T J M B D H hTx hTy hJx hTdiff hJdiff z
  exact (norm_sub_le_norm_sub_add_norm_sub
    (positionPullbackFlux A T J y w) (positionPullbackFlux A T J y z)
      (positionPullbackFlux A T J x z)).trans
    ((add_le_add hstate hspace').trans_eq (add_comm _ _))


end WeightedCalderon.Extension
