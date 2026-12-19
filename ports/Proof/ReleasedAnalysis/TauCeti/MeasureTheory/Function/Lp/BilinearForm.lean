/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib
public import Mathlib.MeasureTheory.Function.Holder

/-! From Proof/TauCeti/MeasureTheory/Function/Lp/BilinearForm.lean in the Proposition 5.3 release
`f308cb9d8751b6590c8caa28736de77e063a41e1af8cad4e9dfa94819a8299b8`. Module layout adapted for Leanflow v2. -/

 













public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace TauCeti

open ENNReal MeasureTheory

variable {X J : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup J] [NormedSpace ℝ J]

 

@[expose] noncomputable def lpBilinearForm (μ : Measure X) (B : Lp (J →L[ℝ] J →L[ℝ] ℝ) ⊤ μ) :
    Lp J 2 μ →L[ℝ] Lp J 2 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ (J →L[ℝ] ℝ)).lpPairing μ 2 2).comp
    (((ContinuousLinearMap.id ℝ (J →L[ℝ] J →L[ℝ] ℝ)).holderL
      μ ⊤ 2 2) B)

 
@[simp]
theorem lpBilinearForm_apply (μ : Measure X) (B : Lp (J →L[ℝ] J →L[ℝ] ℝ) ⊤ μ) (U V : Lp J 2 μ) :
    lpBilinearForm μ B U V = ∫ x, B x (U x) (V x) ∂μ := by
  rw [lpBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards
      [(ContinuousLinearMap.coeFn_holder (𝕜 := ℝ)
        (E := J →L[ℝ] J →L[ℝ] ℝ) (F := J) (G := J →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (J →L[ℝ] J →L[ℝ] ℝ))
        (r := 2) B U)] with x hx
  simp [hx]

 

theorem lpBilinearForm_congr_ae {μ : Measure X}
    {B B' : Lp (J →L[ℝ] J →L[ℝ] ℝ) ⊤ μ} (hB : B =ᵐ[μ] B') :
    lpBilinearForm μ B = lpBilinearForm μ B' := by
  ext U V
  rw [lpBilinearForm_apply, lpBilinearForm_apply]
  apply integral_congr_ae
  filter_upwards [hB] with x hx
  rw [hx]

 

theorem integrable_bilinear_apply_of_memLp {μ : Measure X}
    {B : X → J →L[ℝ] J →L[ℝ] ℝ} (hB : MemLp B ⊤ μ) (U V : Lp J 2 μ) :
    Integrable (fun x => B x (U x) (V x)) μ := by
   
   
  have hBU : MemLp (fun x => B x (U x)) 2 μ := by
    exact ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ)
      (E := J →L[ℝ] J →L[ℝ] ℝ) (F := J) (G := J →L[ℝ] ℝ)
      (B := ContinuousLinearMap.id ℝ (J →L[ℝ] J →L[ℝ] ℝ))
      (p := ⊤) (q := 2) (f := B) (g := fun x => U x) 2 hB (Lp.memLp U)
  exact memLp_one_iff_integrable.mp
    (ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ)
      (E := J →L[ℝ] ℝ) (F := J) (G := ℝ)
      (B := ContinuousLinearMap.id ℝ (J →L[ℝ] ℝ))
      (p := 2) (q := 2) (f := fun x => B x (U x)) (g := fun x => V x) 1 hBU (Lp.memLp V))

end TauCeti

end
