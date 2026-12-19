module
public import ActualLocalScaledSobolevBanach
public import SemiclassicalHilbert
/-! Actual restriction and extension operations in the literal local Hh
Hilbert norm. Full weak graphs are retained. Fixed-map lifts are actual
CLMs on the constructed Banach carriers; local nonlinear bounds follow
from a genuine common extension bound and the proved whole-space bound.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_scaled_Sobolev_lift_of_native_operator
    {n a b : ℕ} (Ω V : Set (ℝ^n)) (h : ℝ) [Fact (0<h)]
    (A : WkpSpaceOn n a 2 Ω →L[ℝ] WkpSpaceOn n b 2 V)
    (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ F : WkpSpaceOn n a 2 Ω,
      localScaledHilbertNorm h (A F) ≤ C*localScaledHilbertNorm h F) :
    ∃ Q : ActualLocalScaledSobolev (m:=a) Ω h →L[ℝ]
      ActualLocalScaledSobolev (m:=b) V h,
      ‖Q‖ ≤ C ∧ ∀ F : ActualLocalScaledSobolev (m:=a) Ω h,
        (show WkpSpaceOn n b 2 V from Q F)=
          A (show WkpSpaceOn n a 2 Ω from F) := by
  let L : ActualLocalScaledSobolev (m:=a) Ω h →ₗ[ℝ]
      ActualLocalScaledSobolev (m:=b) V h := A.toLinearMap
  have hNorm (F : ActualLocalScaledSobolev (m:=a) Ω h) : ‖L F‖ ≤ C*‖F‖ := by
    rw [actual_local_scaled_sobolev_norm V h,actual_local_scaled_sobolev_norm Ω h]
    exact hA F
  refine ⟨L.mkContinuous C hNorm,ContinuousLinearMap.opNorm_le_bound _ hC hNorm,?_⟩
  intro F
  rfl

theorem actual_local_scaled_Hilbert_restrict_le {n k : ℕ}
    {Ω V : Set (ℝ^n)} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 Ω) :
    localScaledHilbertNorm h (restrictCLM hV hVΩ U) ≤ localScaledHilbertNorm h U := by
  unfold localScaledHilbertNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro alpha _
  have he : wkpCoordinateCLM alpha (restrictCLM hV hVΩ U)=
      restrictDerivLp hVΩ (wkpCoordinateCLM alpha U) := rfl
  rw [he]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hh _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_restrictDerivLp_le hVΩ _) (pow_nonneg hh _)) 2

def actualLocalExtendedNonlinearity {n a b : ℕ}
    (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω)
    (E : WkpSpaceOn n a 2 Ω →L[ℝ] WkpSpaceOn n a 2 univ)
    (N : WkpSpaceOn n a 2 univ → WkpSpaceOn n b 2 univ)
    (F : WkpSpaceOn n a 2 Ω) : WkpSpaceOn n b 2 Ω :=
  restrictCLM hΩ.measurableSet (subset_univ Ω) (N (E F))

theorem actual_local_scaled_nonlinear_difference_of_extension
    {n a b : ℕ} (Ω : Set (ℝ^n)) (hΩ : IsOpen Ω)
    (h : ℝ) (hh : 0<h)
    (E : WkpSpaceOn n a 2 Ω →L[ℝ] WkpSpaceOn n a 2 univ)
    (Ce L delta : ℝ) (hCe : 0 ≤ Ce) (hL : 0 ≤ L)
    (hE : ∀ F : WkpSpaceOn n a 2 Ω,
      scaledHilbertNorm h (E F) ≤ Ce*localScaledHilbertNorm h F)
    (N : WkpSpaceOn n a 2 univ → WkpSpaceOn n b 2 univ)
    (hN : ∀ U V : WkpSpaceOn n a 2 univ,
      h^(-(n:ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V) ≤ delta →
      scaledHilbertNorm h (N U-N V) ≤
        L*h^(-(n:ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)*
          scaledHilbertNorm h (U-V))
    (U V : WkpSpaceOn n a 2 Ω)
    (hSmall : h^(-(n:ℝ)/2)*(Ce*(localScaledHilbertNorm h U+
      localScaledHilbertNorm h V)) ≤ delta) :
    localScaledHilbertNorm h
      (actualLocalExtendedNonlinearity Ω hΩ E N U-
        actualLocalExtendedNonlinearity Ω hΩ E N V) ≤
      (L*Ce^2)*h^(-(n:ℝ)/2)*
        (localScaledHilbertNorm h U+localScaledHilbertNorm h V)*
          localScaledHilbertNorm h (U-V) := by
  have hp : 0 ≤ h^(-(n:ℝ)/2) := Real.rpow_nonneg hh.le _
  have hSum : scaledHilbertNorm h (E U)+scaledHilbertNorm h (E V) ≤
      Ce*(localScaledHilbertNorm h U+localScaledHilbertNorm h V) := by
    calc
      _ ≤ Ce*localScaledHilbertNorm h U+Ce*localScaledHilbertNorm h V :=
        add_le_add (hE U) (hE V)
      _ = _ := by ring
  have hDiff : scaledHilbertNorm h (E U-E V) ≤ Ce*localScaledHilbertNorm h (U-V) := by
    rw [←map_sub]
    exact hE _
  have hBound := hN (E U) (E V)
    ((mul_le_mul_of_nonneg_left hSum hp).trans hSmall)
  unfold actualLocalExtendedNonlinearity
  rw [←map_sub]
  have hRestr := actual_local_scaled_Hilbert_restrict_le hΩ.measurableSet
    (subset_univ Ω) hh.le (N (E U)-N (E V))
  change localScaledHilbertNorm h _ ≤ _ at hRestr
  have hFinal := hRestr.trans hBound
  refine hFinal.trans ?_
  have hCoef : 0 ≤ L*h^(-(n:ℝ)/2) := mul_nonneg hL hp
  have hLocalSum : 0 ≤ localScaledHilbertNorm h U+localScaledHilbertNorm h V :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ (L*h^(-(n:ℝ)/2))*
        (Ce*(localScaledHilbertNorm h U+localScaledHilbertNorm h V))*
        (Ce*localScaledHilbertNorm h (U-V)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSum hCoef) hDiff
        (Real.sqrt_nonneg _) (mul_nonneg hCoef (mul_nonneg hCe hLocalSum))
    _ = _ := by ring

end WeightedCalderon.Friedrichs
end
