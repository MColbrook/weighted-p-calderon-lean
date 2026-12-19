module
public import ActualLiteralConjugatedQuadraticCorrection
/-! Explicit literal-map T(0), all-ball Lipschitz, half-contraction and ball invariance.
The analytic CLM bounds are the same honest auxiliary inputs as the accepted
quadratic correction theorem. Adapted from the complete hEM/hLip/hQf proof
in ActualLiteralConjugatedQuadraticCorrection.lean, Codex AI.
New estimate extraction: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actual_literal_conjugated_correction_ball_behavior [CompleteSpace X]
    (h d Cr Cs Cm Ce L delta rho F0 : ℝ) (hh : 0<h)
    (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm) (hCe : 0 ≤ Ce)
    (hL : 0 ≤ L) (hRho : 0 ≤ rho) (hF0 : 0 ≤ F0)
    (R : Y →L[ℝ] X) (S : Y →L[ℝ] Y) (M : W →L[ℝ] W)
    (E : X →L[ℝ] W) (N : W→Y) (f : Y)
    (hR : ‖R‖ ≤ Cr/h) (hS : ‖S‖ ≤ Cs)
    (hM : ‖M‖ ≤ Cm) (hE : ‖E‖ ≤ Ce)
    (hf : ‖f‖ ≤ F0) (hN0 : N 0=0)
    (hN : ∀ r : ℝ,0 ≤ r → h^(-d)*r ≤ delta → ∀ u v : W,
      ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖N u-N v‖ ≤ (L*h^(-d))*r*‖u-v‖)
    (hDomain : h^(-d)*((Cm*Ce)*rho) ≤ delta)
    (hData : ((Cr/h)*Cs)*F0 ≤ rho/2)
    (hContract : ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho ≤ 1/2) :
    let T := actualLiteralConjugatedCorrectionMap R S M E N f
    ‖T 0‖ ≤ ((Cr/h)*Cs)*F0 ∧
    (∀ v w : X,‖v‖ ≤ rho → ‖w‖ ≤ rho →
      ‖T v-T w‖ ≤ ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho*‖v-w‖ ∧
      ‖T v-T w‖ ≤ (1/2:ℝ)*‖v-w‖) ∧
    ∀ v : X,‖v‖ ≤ rho → ‖T v‖ ≤ rho := by
  let K := Cm*Ce
  have hK : 0 ≤ K := mul_nonneg hCm hCe
  have hPower : 0 ≤ h^(-d) := Real.rpow_nonneg hh.le _
  let Q := R.comp S
  let NN := fun v : X => N (M (E v))
  have hQ : ‖Q‖ ≤ (Cr/h)*Cs :=
    (ContinuousLinearMap.opNorm_comp_le R S).trans
      (mul_le_mul hR hS (norm_nonneg _) (div_nonneg hCr hh.le))
  have hEM (v : X) : ‖M (E v)‖ ≤ K*‖v‖ :=
    ((M.le_of_opNorm_le hM _).trans
      (mul_le_mul_of_nonneg_left (E.le_of_opNorm_le hE _) hCm)).trans_eq (by ring)
  have hEMDiff (v w : X) : ‖M (E v)-M (E w)‖ ≤ K*‖v-w‖ := by
    rw [←map_sub,←map_sub]
    exact hEM _
  have hNN0 : NN 0=0 := by simp only [NN,map_zero,hN0]
  have hLip (v w : X) (hv : ‖v‖ ≤ rho) (hw : ‖w‖ ≤ rho) :
      ‖NN v-NN w‖ ≤ (L*K^2*h^(-d))*rho*‖v-w‖ := by
    have hv' := (hEM v).trans (mul_le_mul_of_nonneg_left hv hK)
    have hw' := (hEM w).trans (mul_le_mul_of_nonneg_left hw hK)
    have hb := hN (K*rho) (mul_nonneg hK hRho) hDomain _ _ hv' hw'
    exact (hb.trans
      (mul_le_mul_of_nonneg_left (hEMDiff v w)
        (mul_nonneg (mul_nonneg hL hPower) (mul_nonneg hK hRho)))).trans_eq (by ring)
  have hQf : ‖Q f‖ ≤ ((Cr/h)*Cs)*F0 :=
    (Q.le_opNorm f).trans
      (mul_le_mul hQ hf (norm_nonneg _) (mul_nonneg (div_nonneg hCr hh.le) hCs))
  let T := actualLiteralConjugatedCorrectionMap R S M E N f
  have hT0 : ‖T 0‖ ≤ ((Cr/h)*Cs)*F0 := by
    change ‖-Q (f+NN 0)‖ ≤ ((Cr/h)*Cs)*F0
    rw [hNN0,add_zero,norm_neg]
    exact hQf
  have hDiff (v w : X) : T v-T w= -Q (NN v-NN w) := by
    change -Q (f+NN v)-(-Q (f+NN w))= -Q (NN v-NN w)
    simp only [map_sub,map_add]
    abel
  have hTBound (v w : X) (hv : ‖v‖ ≤ rho) (hw : ‖w‖ ≤ rho) :
      ‖T v-T w‖ ≤ ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho*‖v-w‖ := by
    rw [hDiff,norm_neg]
    exact ((Q.le_opNorm _).trans
      (mul_le_mul hQ (hLip v w hv hw) (norm_nonneg _)
        (mul_nonneg (div_nonneg hCr hh.le) hCs))).trans_eq (by
          dsimp only [K]
          ring)
  have hHalf (v w : X) (hv : ‖v‖ ≤ rho) (hw : ‖w‖ ≤ rho) :
      ‖T v-T w‖ ≤ (1/2:ℝ)*‖v-w‖ :=
    (hTBound v w hv hw).trans
      (mul_le_mul_of_nonneg_right hContract (norm_nonneg _))
  refine ⟨hT0,(fun v w hv hw => ⟨hTBound v w hv hw,hHalf v w hv hw⟩),?_⟩
  intro v hv
  have hZero : ‖(0 : X)‖ ≤ rho := by simpa only [norm_zero] using hRho
  have hvZero : ‖T v-T 0‖ ≤ (1/2:ℝ)*‖v‖ := by
    simpa only [sub_zero] using hHalf v 0 hv hZero
  calc
    ‖T v‖ = ‖(T v-T 0)+T 0‖ := by
      congr 1
      abel
    _ ≤ ‖T v-T 0‖+‖T 0‖ := norm_add_le _ _
    _ ≤ (1/2:ℝ)*‖v‖+rho/2 := add_le_add hvZero (hT0.trans hData)
    _ ≤ (1/2:ℝ)*rho+rho/2 :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1/2)) le_rfl
    _ = rho := by ring

end WeightedCalderon.Nonlinear
end
