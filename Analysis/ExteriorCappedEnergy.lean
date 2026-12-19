module
public import ExteriorGradientDerivative
public import CappedGradientEnergy

/-! True positive principal energy of exterior capped-power gradient tests.
The actual derivative of the constructed smooth test map is a scalar
identity term plus a positive radial rank-one term. The genuine finite
basis identity proves its principal coercivity against any elliptic B.
No unknown range, PDE energy inequality or derivative-matrix certificate
is supplied. Reuse attributed capped constitutive calculus/basis energy
and Mathlib smooth-transition derivative; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open WeightedCalderon.CriticalRegularity
open scoped NNReal ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 def nativeExteriorPowerWeight {n : ℕ} (A r τ : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
    nativeExteriorGate A a * cappedGradientBase 1 τ a ^ (r/2)

 def nativeExteriorPowerRank {n : ℕ} (A r τ : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
    nativeExteriorGate A a * (cappedGradientBase 1 τ a ^ (r/2) * r * τ^2 /
      ((τ+‖a‖^2)^2*cappedGradientBase 1 τ a)) +
        2*deriv Real.smoothTransition (‖a‖^2-A)*cappedGradientBase 1 τ a ^ (r/2)

 theorem nativeExteriorCappedFlux_fderiv_apply {n : ℕ} (A r τ : ℝ) (hτ : 0 < τ)
    (a v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) a v=
        nativeExteriorPowerWeight A r τ a • v+
          (nativeExteriorPowerRank A r τ a * ⟪a, v⟫_ℝ) • a := by
  have hJ : ContDiff ℝ 1 (cappedRegularizedFlux (r+2) 1 1 τ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff (r+2) 1 1 τ (by norm_num) hτ).of_le (by simp)
  rw [nativeExteriorFlux_fderiv_apply A _ hJ a v,
    (hasFDerivAt_cappedRegularizedFlux (r+2) 1 1 τ (by norm_num) hτ a).fderiv]
  have he : r+2-2=r := by ring
  simp only [cappedRegularizedFlux,cappedRegularizedTensor,he,one_mul,
    add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,nativeExteriorPowerWeight,
    nativeExteriorPowerRank,smul_add,smul_smul]
  module

 theorem nativeExteriorCappedFlux_fderiv_symmetric {n : ℕ} (A r τ : ℝ) (hτ : 0 < τ)
    (a v w : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) a v,w⟫_ℝ=
      ⟪v,fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) a w⟫_ℝ := by
  rw [nativeExteriorCappedFlux_fderiv_apply A r τ hτ a v,
    nativeExteriorCappedFlux_fderiv_apply A r τ hτ a w]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right]
  rw [real_inner_comm v a]
  ring

 theorem nativeExteriorPowerWeight_nonneg {n : ℕ} (A r τ : ℝ) (hτ : 0 < τ)
    (a : EuclideanSpace ℝ (Fin n)) : 0 ≤ nativeExteriorPowerWeight A r τ a := by
  have hg := nativeExteriorGate_nonneg A a
  have hb := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  unfold nativeExteriorPowerWeight
  positivity

 theorem nativeExteriorPowerRank_nonneg {n : ℕ} (A r τ : ℝ)
    (hr : 0 ≤ r) (hτ : 0 < τ) (a : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nativeExteriorPowerRank A r τ a := by
  have hg := nativeExteriorGate_nonneg A a
  have hb := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  have hd := smoothTransition_deriv_nonneg (‖a‖^2-A)
  unfold nativeExteriorPowerRank
  positivity

 theorem exterior_capped_gradient_principal_energy_lower {n : ℕ}
    (B H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hB : ∀ v,θ*‖v‖^2 ≤ ⟪B v,v⟫_ℝ)
    (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (a : EuclideanSpace ℝ (Fin n)) :
    nativeExteriorPowerWeight A r τ a * θ *
        (∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2) ≤
      ∑ i : Fin n,⟪B (H (EuclideanSpace.single i 1)),
        H (fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) a
          (EuclideanSpace.single i 1))⟫_ℝ := by
  let α := nativeExteriorPowerWeight A r τ a
  let β := nativeExteriorPowerRank A r τ a
  have hα : 0 ≤ α := nativeExteriorPowerWeight_nonneg A r τ hτ a
  have hβ : 0 ≤ β := nativeExteriorPowerRank_nonneg A r τ hr hτ a
  have hdiag : θ*(∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2) ≤
      ∑ i : Fin n,⟪B (H (EuclideanSpace.single i 1)),H (EuclideanSpace.single i 1)⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => hB _)
  have heq : (∑ i : Fin n,⟪B (H (EuclideanSpace.single i 1)),
      H (fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) a
        (EuclideanSpace.single i 1))⟫_ℝ)=
      α*(∑ i : Fin n,⟪B (H (EuclideanSpace.single i 1)),H (EuclideanSpace.single i 1)⟫_ℝ)+
        β*⟪B (H a),H a⟫_ℝ := by
    simp_rw [nativeExteriorCappedFlux_fderiv_apply A r τ hτ a]
    simp only [EuclideanSpace.inner_single_right,conj_trivial,one_mul]
    exact radial_tensor_basis_energy_identity B H a α β
  have htail : 0 ≤ β*⟪B (H a),H a⟫_ℝ :=
    mul_nonneg hβ ((mul_nonneg hθ (sq_nonneg _)).trans (hB _))
  rw [heq]
  have hm := mul_le_mul_of_nonneg_left hdiag hα
  have hm' : α*θ*(∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2) ≤
      α*(∑ i : Fin n,⟪B (H (EuclideanSpace.single i 1)),H (EuclideanSpace.single i 1)⟫_ℝ) := by
    simpa only [mul_assoc] using hm
  exact hm'.trans (le_add_of_nonneg_right htail)

end WeightedCalderon.Extension
