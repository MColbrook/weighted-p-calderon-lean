module
public import ActualLocalScaledSobolevOperators
public import ActualLiteralConjugatedCorrectionBallBehavior
public import ActualNativeHhLiteralConjugatedMap
/-! Literal E / exp(-Psi) / N / eta0*exp(Psi) / R contraction on
the EXACT native local Hh Banach carrier. Operator bounds are
genuine Hh bounds of the supplied native maps, not an equivalent
unscaled norm. The result is the SAME full weak graph and literal
fixed-point identity. Natural factories discharge these inputs.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_Hh_literal_conjugated_correction_ball_behavior
    {n k : ℕ} (Ω V : Set (ℝ^n)) (h : ℝ) [Fact (0<h)]
    (d Cr Cs Cm Ce L delta rho F0 : ℝ)
    (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm) (hCe : 0 ≤ Ce)
    (hL : 0 ≤ L) (hRho : 0 ≤ rho) (hF0 : 0 ≤ F0)
    (R : ActualLocalScaledSobolev (m:=k) Ω h →L[ℝ]
      ActualLocalScaledSobolev (m:=k+2) V h)
    (S : WkpSpaceOn n k 2 Ω →L[ℝ] WkpSpaceOn n k 2 Ω)
    (M : WkpSpaceOn n (k+2) 2 Ω →L[ℝ] WkpSpaceOn n (k+2) 2 Ω)
    (E : WkpSpaceOn n (k+2) 2 V →L[ℝ] WkpSpaceOn n (k+2) 2 Ω)
    (N : WkpSpaceOn n (k+2) 2 Ω → WkpSpaceOn n k 2 Ω)
    (f : WkpSpaceOn n k 2 Ω)
    (hR : ‖R‖ ≤ Cr/h)
    (hS : ∀ F,localScaledHilbertNorm h (S F) ≤ Cs*localScaledHilbertNorm h F)
    (hM : ∀ F,localScaledHilbertNorm h (M F) ≤ Cm*localScaledHilbertNorm h F)
    (hE : ∀ F,localScaledHilbertNorm h (E F) ≤ Ce*localScaledHilbertNorm h F)
    (hf : localScaledHilbertNorm h f ≤ F0) (hN0 : N 0=0)
    (hN : ∀ r : ℝ,0 ≤ r → h^(-d)*r ≤ delta →
      ∀ u v : WkpSpaceOn n (k+2) 2 Ω,
        localScaledHilbertNorm h u ≤ r → localScaledHilbertNorm h v ≤ r →
        localScaledHilbertNorm h (N u-N v) ≤
          (L*h^(-d))*r*localScaledHilbertNorm h (u-v))
    (hDomain : h^(-d)*((Cm*Ce)*rho) ≤ delta)
    (hData : ((Cr/h)*Cs)*F0 ≤ rho/2)
    (hContract : ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho ≤ 1/2) :
    let T := actualNativeHhLiteralConjugatedMap Ω V h R S M E N f
    localScaledHilbertNorm h (T 0) ≤ ((Cr/h)*Cs)*F0 ∧
    (∀ v w : WkpSpaceOn n (k+2) 2 V,
      localScaledHilbertNorm h v ≤ rho → localScaledHilbertNorm h w ≤ rho →
      localScaledHilbertNorm h (T v-T w) ≤
        ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho*localScaledHilbertNorm h (v-w) ∧
      localScaledHilbertNorm h (T v-T w) ≤ (1/2:ℝ)*localScaledHilbertNorm h (v-w)) ∧
    ∀ v : WkpSpaceOn n (k+2) 2 V,
      localScaledHilbertNorm h v ≤ rho → localScaledHilbertNorm h (T v) ≤ rho := by
  have hh : 0<h := Fact.out
  obtain ⟨SS,hSS,hSSRead⟩ :=
    exists_actual_scaled_Sobolev_lift_of_native_operator Ω Ω h S Cs hCs hS
  obtain ⟨MM,hMM,hMMRead⟩ :=
    exists_actual_scaled_Sobolev_lift_of_native_operator Ω Ω h M Cm hCm hM
  obtain ⟨EE,hEE,hEERead⟩ :=
    exists_actual_scaled_Sobolev_lift_of_native_operator V Ω h E Ce hCe hE
  let NN : ActualLocalScaledSobolev (m:=k+2) Ω h →
      ActualLocalScaledSobolev (m:=k) Ω h := N
  let ff : ActualLocalScaledSobolev (m:=k) Ω h := f
  have hff : ‖ff‖ ≤ F0 := by
    rw [actual_local_scaled_sobolev_norm]
    exact hf
  have hNN0 : NN 0=0 := hN0
  have hNN : ∀ r : ℝ,0 ≤ r → h^(-d)*r ≤ delta →
      ∀ u v : ActualLocalScaledSobolev (m:=k+2) Ω h,
        ‖u‖ ≤ r → ‖v‖ ≤ r →
        ‖NN u-NN v‖ ≤ (L*h^(-d))*r*‖u-v‖ := by
    intro r hr hd u v hu hv
    rw [actual_local_scaled_sobolev_norm] at hu hv ⊢
    rw [actual_local_scaled_sobolev_norm]
    exact hN r hr hd u v hu hv
  have hb := actual_literal_conjugated_correction_ball_behavior
    h d Cr Cs Cm Ce L delta rho F0 hh hCr hCs hCm hCe hL hRho hF0
    R SS MM EE NN ff hR hSS hMM hEE hff hNN0 hNN hDomain hData hContract
  let T := actualNativeHhLiteralConjugatedMap Ω V h R S M E N f
  let TT := actualLiteralConjugatedCorrectionMap
    (X:=ActualLocalScaledSobolev (m:=k+2) V h)
    (Y:=ActualLocalScaledSobolev (m:=k) Ω h)
    (W:=ActualLocalScaledSobolev (m:=k+2) Ω h) R SS MM EE NN ff
  have hT (w : ActualLocalScaledSobolev (m:=k+2) V h) :
      TT w=(show ActualLocalScaledSobolev (m:=k+2) V h from T w) :=
    actual_native_Hh_literal_conjugated_map_eq Ω V h R S M E N f
      SS MM EE hSSRead hMMRead hEERead w
  have hNorm (w : WkpSpaceOn n (k+2) 2 V) :
      ‖TT (show ActualLocalScaledSobolev (m:=k+2) V h from w)‖=
        localScaledHilbertNorm h (T w) := by
    rw [hT,actual_local_scaled_sobolev_norm]
  have hDiff (v w : WkpSpaceOn n (k+2) 2 V) :
      ‖TT (show ActualLocalScaledSobolev (m:=k+2) V h from v)-
        TT (show ActualLocalScaledSobolev (m:=k+2) V h from w)‖=
        localScaledHilbertNorm h (T v-T w) := by
    rw [hT,hT,actual_local_scaled_sobolev_norm]
  refine ⟨?_,?_,?_⟩
  · rw [←hNorm 0]
    exact hb.1
  · intro v w hv hw
    have hv' : ‖(show ActualLocalScaledSobolev (m:=k+2) V h from v)‖ ≤ rho :=
      (actual_local_scaled_sobolev_norm V h v).trans_le hv
    have hw' : ‖(show ActualLocalScaledSobolev (m:=k+2) V h from w)‖ ≤ rho :=
      (actual_local_scaled_sobolev_norm V h w).trans_le hw
    have hr := hb.2.1
      (show ActualLocalScaledSobolev (m:=k+2) V h from v)
      (show ActualLocalScaledSobolev (m:=k+2) V h from w) hv' hw'
    change ‖TT _-TT _‖ ≤ _ ∧ ‖TT _-TT _‖ ≤ _ at hr
    rw [hDiff,actual_local_scaled_sobolev_norm] at hr
    exact hr
  · intro v hv
    have hv' : ‖(show ActualLocalScaledSobolev (m:=k+2) V h from v)‖ ≤ rho :=
      (actual_local_scaled_sobolev_norm V h v).trans_le hv
    have hr := hb.2.2 (show ActualLocalScaledSobolev (m:=k+2) V h from v) hv'
    change ‖TT _‖ ≤ _ at hr
    rw [hNorm] at hr
    exact hr

end WeightedCalderon.Nonlinear
end
