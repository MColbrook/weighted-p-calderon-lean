module
public import ActualAllRealOrderSemiclassicalQuadraticCorrection
/-! Exact conjugated map with the SAME E, eta/exponential source
multiplier S, inverse exponential M, and actual right inverse R.
All nonlinear and inverse constants are propagated through these
actual operators before applying the genuine quadratic Banach theorem.
This is a generic norm calculation, suitable for the exact Hh carrier;
the original coefficient/extension factories supply its analytic inputs.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualLiteralConjugatedCorrectionMap
    (R : Y →L[ℝ] X) (S : Y →L[ℝ] Y) (M : W →L[ℝ] W)
    (E : X →L[ℝ] W) (N : W→Y) (f : Y) (v : X) : X :=
  -R (S (f+N (M (E v))))

theorem exists_actual_literal_conjugated_quadratic_correction [CompleteSpace X]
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
    ∃ v : X,‖v‖ ≤ rho ∧ ‖v‖ ≤ 2*((Cr/h)*Cs)*F0 ∧
      v=actualLiteralConjugatedCorrectionMap R S M E N f v ∧
      ∀ w : X,‖w‖ ≤ rho →
        w=actualLiteralConjugatedCorrectionMap R S M E N f w → w=v := by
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
  have hQL : ‖Q‖*(L*K^2*h^(-d))*rho ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ
        (mul_nonneg (mul_nonneg hL (sq_nonneg K)) hPower)) hRho).trans hContract
  have hQf : ‖Q f‖ ≤ ((Cr/h)*Cs)*F0 :=
    (Q.le_opNorm f).trans
      (mul_le_mul hQ hf (norm_nonneg _) (mul_nonneg (div_nonneg hCr hh.le) hCs))
  obtain ⟨v,hv,hvb,heq,hUnique⟩ :=
    exists_unique_quadratic_correction_with_norm Q NN f rho (L*K^2*h^(-d))
      hRho hNN0 (hQf.trans hData) hQL hLip
  refine ⟨v,hv,?_,heq,hUnique⟩
  exact (hvb.trans (mul_le_mul_of_nonneg_left hQf (by norm_num))).trans_eq (by ring)

end WeightedCalderon.Nonlinear
end
