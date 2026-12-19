module
public import LocalSemiclassicalHilbert
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
/-! The manuscript's simultaneous-order extension calculation, on actual
full weak Sobolev graphs. A genuine family of bounded maps sharing one
L2-base map automatically has ONE uniform semiclassical constant.
The constant is derived from the finite family of CLM norms. No scaled
bound is an input. This generic calculation DOES NOT construct a
smooth-domain extension family. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_norm_le_coordinate_sum {n m : ℕ}
    {V : Set (ℝ^n)} (U : WkpSpaceOn n m 2 V) :
    ‖U‖ ≤ ∑ α : DerivIndex n m,‖wkpCoordinateCLM α U‖ := by
  change ‖U.val‖ ≤ _
  rw [PiLp.norm_eq_of_L2]
  have hs : (∑ α : DerivIndex n m,‖wkpCoordinateCLM α U‖^2) ≤ 
      (∑ α : DerivIndex n m,‖wkpCoordinateCLM α U‖)^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  exact (Real.sqrt_le_sqrt hs).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

theorem actual_scaled_lower_order_norm_le {n m l : ℕ}
    {V : Set (ℝ^n)} (hlm : l ≤  m) (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (U : WkpSpaceOn n m 2 V) :
    h^l*‖lowerOrderCLM hlm U‖ ≤ 
      (Fintype.card (DerivIndex n l):ℝ)*scaledGraphSum h U := by
  calc
    _ ≤ h^l*(∑ β : DerivIndex n l,‖wkpCoordinateCLM β (lowerOrderCLM hlm U)‖) :=
      mul_le_mul_of_nonneg_left (actual_native_norm_le_coordinate_sum _) (pow_nonneg hh _)
    _=∑ β : DerivIndex n l,h^l*‖wkpCoordinateCLM (β.castOrder hlm) U‖ := by
      rw [Finset.mul_sum]
      simp only [wkpCoordinateCLM_apply,lowerOrderCLM_apply]
    _ ≤ ∑ _β : DerivIndex n l,scaledGraphSum h U := by
      apply Finset.sum_le_sum
      intro β _
      have hPow : h^l ≤ h^β.toList.length := by
        have he : h^l=h^(l-β.toList.length)*h^β.toList.length := by
          rw [←pow_add]
          congr 1
          have hb := β.toList_length_le
          omega
        rw [he]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hh hh1)
          (pow_nonneg hh _)).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)).trans
        (by simpa only [DerivIndex.castOrder_toList] using
          scaledGraphSum_coordinate_le hh U (β.castOrder hlm))
    _=_ := by simp

theorem exists_actual_common_Sobolev_uniform_scaled_bound
    {n m : ℕ} {V Ω : Set (ℝ^n)} (hΩ : IsOpen Ω)
    (T0 : DerivLp n 2 V →L[ℝ] DerivLp n 2 Ω)
    (E : (j : Fin (m+1)) → WkpSpaceOn n j.val 2 V →L[ℝ] WkpSpaceOn n j.val 2 Ω)
    (hBase : ∀ j,wkpBaseCoordinateCLM.comp (E j)=T0.comp wkpBaseCoordinateCLM) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0 ≤ h → h ≤ 1 → ∀ U : WkpSpaceOn n m 2 V,
      localScaledHilbertNorm h (E ⟨m,by omega⟩ U) ≤ C*localScaledHilbertNorm h U := by
  classical
  let top : Fin (m+1) := ⟨m,by omega⟩
  let B : ℝ := 1+∑ j : Fin (m+1),‖E j‖*(Fintype.card (DerivIndex n j.val):ℝ)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg (E j)) (by positivity)))
  have hBj (j : Fin (m+1)) : ‖E j‖*(Fintype.card (DerivIndex n j.val):ℝ)  ≤  B := by
    dsimp only [B]
    exact (Finset.single_le_sum
      (f:=fun q : Fin (m+1) => ‖E q‖*(Fintype.card (DerivIndex n q.val):ℝ))
      (fun q _ => mul_nonneg (norm_nonneg (E q)) (by positivity))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hCard : 0<(Fintype.card (DerivIndex n m):ℝ) := by
    have : Nonempty (DerivIndex n m) := ⟨baseIndex n m⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨B*(Fintype.card (DerivIndex n m):ℝ)^2,
    mul_pos (lt_of_lt_of_le zero_lt_one hB) (sq_pos_of_pos hCard),?_⟩
  intro h hh hh1 U
  have hRow (α : DerivIndex n m) :
      h^α.toList.length*‖wkpCoordinateCLM α (E top U)‖ ≤ B*scaledGraphSum h U := by
    let l : Fin (m+1) := ⟨α.toList.length,by have ha:=α.toList_length_le; omega⟩
    have hlm : l.val ≤  m := by have ha:=α.toList_length_le; exact ha
    let β : DerivIndex n l.val := derivIndexOfList α.toList (by rfl)
    have hβ : β.castOrder hlm=α := by
      change derivIndexOfList α.toList α.toList_length_le=α
      exact derivIndexOfList_toList α α.toList_length_le
    have hLow : lowerOrderCLM hlm (E top U)=E l (lowerOrderCLM hlm U) := by
      apply wkpBaseCoordinateCLM_injective hΩ
      have ht := DFunLike.congr_fun (hBase top) U
      have hl := DFunLike.congr_fun (hBase l) (lowerOrderCLM hlm U)
      simp only [ContinuousLinearMap.comp_apply,wkpBaseCoordinateCLM_lowerOrderCLM] at ht hl ⊢
      exact ht.trans hl.symm
    have hNorm : ‖wkpCoordinateCLM α (E top U)‖ ≤ ‖lowerOrderCLM hlm (E top U)‖ := by
      simpa only [wkpCoordinateCLM_apply,lowerOrderCLM_apply,hβ] using
        wkpCoordinateCLM_norm_le β (lowerOrderCLM hlm (E top U))
    calc
      _ ≤ h^l.val*‖lowerOrderCLM hlm (E top U)‖ :=
        mul_le_mul_of_nonneg_left hNorm (pow_nonneg hh _)
      _=h^l.val*‖E l (lowerOrderCLM hlm U)‖ := by rw [hLow]
      _ ≤ h^l.val*(‖E l‖*‖lowerOrderCLM hlm U‖) :=
        mul_le_mul_of_nonneg_left ((E l).le_opNorm _) (pow_nonneg hh _)
      _=‖E l‖*(h^l.val*‖lowerOrderCLM hlm U‖) := by ring
      _ ≤ ‖E l‖*((Fintype.card (DerivIndex n l.val):ℝ)*scaledGraphSum h U) :=
        mul_le_mul_of_nonneg_left (actual_scaled_lower_order_norm_le hlm h hh hh1 U)
          (norm_nonneg (E l))
      _ ≤ B*scaledGraphSum h U := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hBj l) (scaledGraphSum_nonneg hh U)
  calc
    _ ≤ scaledGraphSum h (E top U) := (localScaledHilbertNorm_compare_sum hh _).1
    _ ≤ (Fintype.card (DerivIndex n m):ℝ)*(B*scaledGraphSum h U) := by
      exact (Finset.sum_le_sum (fun α _ => hRow α)).trans_eq (by simp)
    _ ≤ (Fintype.card (DerivIndex n m):ℝ)*
        (B*((Fintype.card (DerivIndex n m):ℝ)*localScaledHilbertNorm h U)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (localScaledHilbertNorm_compare_sum hh U).2
          (zero_le_one.trans hB)) hCard.le
    _=_ := by ring

end WeightedCalderon.Friedrichs
end
