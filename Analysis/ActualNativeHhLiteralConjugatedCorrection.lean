module
public import ActualLocalScaledSobolevOperators
public import ActualLiteralConjugatedQuadraticCorrection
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

theorem exists_actual_native_Hh_literal_conjugated_correction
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
    ∃ v : WkpSpaceOn n (k+2) 2 V,
      localScaledHilbertNorm h v ≤ rho ∧
      localScaledHilbertNorm h v ≤ 2*((Cr/h)*Cs)*F0 ∧
      v=-(show WkpSpaceOn n (k+2) 2 V from
        R (show ActualLocalScaledSobolev (m:=k) Ω h from S (f+N (M (E v))))) ∧
      ∀ w : WkpSpaceOn n (k+2) 2 V,localScaledHilbertNorm h w ≤ rho →
        w=-(show WkpSpaceOn n (k+2) 2 V from
          R (show ActualLocalScaledSobolev (m:=k) Ω h from S (f+N (M (E w))))) → w=v := by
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
  obtain ⟨v,hv,hSharp,hFix,hUnique⟩ :=
    exists_actual_literal_conjugated_quadratic_correction
      h d Cr Cs Cm Ce L delta rho F0 hh hCr hCs hCm hCe hL hRho hF0
      R SS MM EE NN ff hR hSS hMM hEE hff hNN0 hNN hDomain hData hContract
  have hT (w : ActualLocalScaledSobolev (m:=k+2) V h) :
      actualLiteralConjugatedCorrectionMap R SS MM EE NN ff w=
        -(show WkpSpaceOn n (k+2) 2 V from
          R (show ActualLocalScaledSobolev (m:=k) Ω h from S (f+N (M (E w))))) := by
    unfold actualLiteralConjugatedCorrectionMap
    have he : EE w=(show ActualLocalScaledSobolev (m:=k+2) Ω h from E w) := hEERead w
    have hm : MM (EE w)=(show ActualLocalScaledSobolev (m:=k+2) Ω h from M (E w)) :=
      (congrArg MM he).trans (hMMRead (show ActualLocalScaledSobolev (m:=k+2) Ω h from E w))
    have hx : ff+NN (MM (EE w))=
        (show ActualLocalScaledSobolev (m:=k) Ω h from f+N (M (E w))) :=
      congrArg (fun z : ActualLocalScaledSobolev (m:=k+2) Ω h => ff+NN z) hm
    have hs : SS (ff+NN (MM (EE w)))=
        (show ActualLocalScaledSobolev (m:=k) Ω h from S (f+N (M (E w)))) :=
      (congrArg SS hx).trans
        (hSSRead (show ActualLocalScaledSobolev (m:=k) Ω h from f+N (M (E w))))
    exact congrArg (fun F : ActualLocalScaledSobolev (m:=k) Ω h =>
      (show WkpSpaceOn n (k+2) 2 V from -R F)) hs
  refine ⟨v,?_,?_,hFix.trans (hT v),?_⟩
  · exact (actual_local_scaled_sobolev_norm V h v).symm.trans_le hv
  · exact (actual_local_scaled_sobolev_norm V h v).symm.trans_le hSharp
  · intro w hw heq
    apply hUnique (show ActualLocalScaledSobolev (m:=k+2) V h from w)
    · exact (actual_local_scaled_sobolev_norm V h w).trans_le hw
    · exact heq.trans (hT w).symm

end WeightedCalderon.Nonlinear
end
