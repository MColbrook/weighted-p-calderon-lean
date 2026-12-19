module
public import ExteriorCappedEnergy

/-! Full radial principal coercivity and genuine vector-load Young bound.
The positive rank-one term is retained. The load is estimated as an actual
finite Hilbert tuple, with an explicit n^2 factor in the rank-one term.
No derivative of the load, unknown bound or PDE estimate is supplied.
These are pointwise algebraic estimates for the actual exterior test map;
passing from actual weak testing to integral energy remains separate.
Reuse Mathlib finite Hilbert/Cauchy and norm/Young algebra and attributed
actual radial energy identity. New assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open WeightedCalderon.CriticalRegularity
open scoped NNReal ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 private theorem actual_abs_add_le (a b : ℝ) : |a+b| ≤ |a|+|b| := by
  simpa only [Real.norm_eq_abs] using norm_add_le a b

 theorem exterior_capped_gradient_full_principal_energy_lower {n : ℕ}
    (B H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (hθ : 0 ≤ θ) (hB : ∀ v,θ*‖v‖^2 ≤ ⟪B v,v⟫_ℝ)
    (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) (a : EuclideanSpace ℝ (Fin n)) :
    θ*(nativeExteriorPowerWeight A r τ a*(∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2)+
        nativeExteriorPowerRank A r τ a*‖H a‖^2) ≤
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
  rw [heq]
  have hm := add_le_add (mul_le_mul_of_nonneg_left hdiag hα)
    (mul_le_mul_of_nonneg_left (hB (H a)) hβ)
  convert! hm using 1 <;> ring

 theorem finite_vector_radial_sum_norm_bound {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    ‖∑ i : Fin n,a i • F i‖ ≤ (n : ℝ)*‖a‖*
      ‖(WithLp.toLp 2 F : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n)))‖ := by
  let FP : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 F
  calc
    _ ≤ ∑ i : Fin n,‖a i • F i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n,‖a‖*‖FP‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      have hf : ‖F i‖ ≤ ‖FP‖ := PiLp.norm_apply_le FP i
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm a i) hf (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

 theorem exterior_capped_vector_load_identity {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A r τ : ℝ) (hτ : 0 < τ) (a : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,⟪F i,H (fderiv ℝ (nativeExteriorFlux A
      (cappedRegularizedFlux (r+2) 1 1 τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      a (EuclideanSpace.single i 1))⟫_ℝ)=
      nativeExteriorPowerWeight A r τ a *
        ⟪(WithLp.toLp 2 F : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n))),
          WithLp.toLp 2 (fun i : Fin n => H (EuclideanSpace.single i 1))⟫_ℝ+
      nativeExteriorPowerRank A r τ a * ⟪∑ i : Fin n,a i • F i,H a⟫_ℝ := by
  let α := nativeExteriorPowerWeight A r τ a
  let β := nativeExteriorPowerRank A r τ a
  have hm : (∑ i : Fin n,⟪F i,H (EuclideanSpace.single i 1)⟫_ℝ)=
      ⟪(WithLp.toLp 2 F : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n))),
        WithLp.toLp 2 (fun i : Fin n => H (EuclideanSpace.single i 1))⟫_ℝ := by rw [PiLp.inner_apply]
  have hs : (∑ i : Fin n,a i*⟪F i,H a⟫_ℝ)=⟪∑ i : Fin n,a i • F i,H a⟫_ℝ := by
    rw [sum_inner]
    simp only [real_inner_smul_left]
  simp_rw [nativeExteriorCappedFlux_fderiv_apply A r τ hτ a]
  simp only [EuclideanSpace.inner_single_right,conj_trivial,one_mul,
    map_add,map_smul,inner_add_right,inner_smul_right]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hm]
  congr 1
  calc
    (∑ i : Fin n,β*a i*⟪F i,H a⟫_ℝ)=β*(∑ i : Fin n,a i*⟪F i,H a⟫_ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => by ring)
    _ = _ := by rw [hs]

 theorem exterior_capped_vector_load_young {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (hθ : 0 < θ) (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (a : EuclideanSpace ℝ (Fin n)) :
    2*θ*|∑ i : Fin n,⟪F i,H (fderiv ℝ (nativeExteriorFlux A
      (cappedRegularizedFlux (r+2) 1 1 τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      a (EuclideanSpace.single i 1))⟫_ℝ| ≤
      θ^2*(nativeExteriorPowerWeight A r τ a*(∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2)+
        nativeExteriorPowerRank A r τ a*‖H a‖^2)+
      (nativeExteriorPowerWeight A r τ a+
        nativeExteriorPowerRank A r τ a*(n : ℝ)^2*‖a‖^2)*(∑ i : Fin n,‖F i‖^2) := by
  let FP : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 F
  let HP : PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (fun i : Fin n => H (EuclideanSpace.single i 1))
  let V := ∑ i : Fin n,a i • F i
  let α := nativeExteriorPowerWeight A r τ a
  let β := nativeExteriorPowerRank A r τ a
  have hα : 0 ≤ α := nativeExteriorPowerWeight_nonneg A r τ hτ a
  have hβ : 0 ≤ β := nativeExteriorPowerRank_nonneg A r τ hr hτ a
  have hv : ‖V‖ ≤ (n : ℝ)*‖a‖*‖FP‖ := finite_vector_radial_sum_norm_bound F a
  have hsum : |α*⟪FP,HP⟫_ℝ+β*⟪V,H a⟫_ℝ| ≤
      α*‖FP‖*‖HP‖+β*(n : ℝ)*‖a‖*‖FP‖*‖H a‖ := by
    have hb := add_le_add
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm FP HP) hα)
      (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm V (H a)).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) hβ)
    have he : |α*⟪FP,HP⟫_ℝ|+|β*⟪V,H a⟫_ℝ|=
        α*|⟪FP,HP⟫_ℝ|+β*|⟪V,H a⟫_ℝ| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hβ]
    have ht := (actual_abs_add_le (α*⟪FP,HP⟫_ℝ) (β*⟪V,H a⟫_ℝ)).trans (he.le.trans hb)
    convert! ht using 1 <;> ring
  have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*θ)
  have hy1 := mul_nonneg hα (sq_nonneg (θ*‖HP‖-‖FP‖))
  have hy2 := mul_nonneg hβ (sq_nonneg (θ*‖H a‖-(n : ℝ)*‖a‖*‖FP‖))
  have hsF : (∑ i : Fin n,‖F i‖^2)=‖FP‖^2 := (PiLp.norm_sq_eq_of_L2 _ FP).symm
  have hsH : (∑ i : Fin n,‖H (EuclideanSpace.single i 1)‖^2)=‖HP‖^2 :=
    (PiLp.norm_sq_eq_of_L2 _ HP).symm
  rw [exterior_capped_vector_load_identity F H A r τ hτ a,hsF,hsH]
  change 2*θ*|α*⟪FP,HP⟫_ℝ+β*⟪V,H a⟫_ℝ| ≤
    θ^2*(α*‖HP‖^2+β*‖H a‖^2)+(α+β*(n : ℝ)^2*‖a‖^2)*‖FP‖^2
  nlinarith only [hm,hy1,hy2]

end WeightedCalderon.Extension
