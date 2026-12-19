module
public import SemiclassicalHilbert
/-! Exact physical Hh transport of a genuine rescaled Sobolev nonlinear map.
The sharp h^(-n/2) factor is derived from the actual dilation identities.
The analytic ordinary Sobolev bound is an explicit reusable premise;
the source-only actual-flux factory is composed separately.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Semiclassical
open Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualUnrescaledSobolevMap {n a b : ℕ}
    (h : ℝ) (hh : 0<h)
    (N : WkpSpaceOn n a 2 univ → WkpSpaceOn n b 2 univ)
    (U : WkpSpaceOn n a 2 univ) : WkpSpaceOn n b 2 univ :=
  dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne')
    (N (dilationWkpCLM (by norm_num) h hh.ne' U))

theorem actual_scaled_norm_inverse_dilation {n k : ℕ}
    {h : ℝ} (hh : 0<h) (U : WkpSpaceOn n k 2 univ) :
    scaledHilbertNorm h
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U)=
        h^((n:ℝ)/2)*‖U‖ := by
  rw [←normalized_norm_dilation hh]
  have hi : dilationWkpCLM (by norm_num) h hh.ne'
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U)=U := by
    simpa only [inv_inv] using
      dilationWkpCLM_inv_dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U
  rw [hi]

theorem actual_unrescaled_sobolev_map_zero {n a b : ℕ}
    (h : ℝ) (hh : 0<h)
    (N : WkpSpaceOn n a 2 univ → WkpSpaceOn n b 2 univ)
    (hN0 : N 0=0) :
    actualUnrescaledSobolevMap h hh N 0=0 := by
  simp only [actualUnrescaledSobolevMap,map_zero,hN0]

theorem actual_unrescaled_sobolev_map_quadratic_difference
    {n a b : ℕ} (h : ℝ) (hh : 0<h)
    (N : WkpSpaceOn n a 2 univ → WkpSpaceOn n b 2 univ)
    (L delta : ℝ) (hL : 0 ≤ L)
    (hN : ∀ rho : ℝ,0 ≤ rho → rho ≤ delta →
      ∀ A B : WkpSpaceOn n a 2 univ,‖A‖ ≤ rho → ‖B‖ ≤ rho →
      ‖N A-N B‖ ≤ L*rho*‖A-B‖)
    (U V : WkpSpaceOn n a 2 univ)
    (hSmall : h^(-(n:ℝ)/2)*
      (scaledHilbertNorm h U+scaledHilbertNorm h V) ≤ delta) :
    scaledHilbertNorm h
      (actualUnrescaledSobolevMap h hh N U-
        actualUnrescaledSobolevMap h hh N V) ≤
      L*h^(-(n:ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)*
        scaledHilbertNorm h (U-V) := by
  let sigma := h^(-(n:ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)
  have hFactor : 0 ≤ h^(-(n:ℝ)/2) := Real.rpow_nonneg hh.le _
  have hU : 0 ≤ scaledHilbertNorm h U := Real.sqrt_nonneg _
  have hV : 0 ≤ scaledHilbertNorm h V := Real.sqrt_nonneg _
  have hSigma : 0 ≤ sigma := mul_nonneg hFactor (add_nonneg hU hV)
  have hDU : ‖dilationWkpCLM (by norm_num) h hh.ne' U‖ ≤ sigma := by
    rw [norm_dilation_eq_scaledHilbertNorm hh,dilationL2Factor_eq hh]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) hFactor
  have hDV : ‖dilationWkpCLM (by norm_num) h hh.ne' V‖ ≤ sigma := by
    rw [norm_dilation_eq_scaledHilbertNorm hh,dilationL2Factor_eq hh]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU) hFactor
  have hDiff : ‖dilationWkpCLM (by norm_num) h hh.ne' U-
      dilationWkpCLM (by norm_num) h hh.ne' V‖=
      h^(-(n:ℝ)/2)*scaledHilbertNorm h (U-V) := by
    rw [←map_sub,norm_dilation_eq_scaledHilbertNorm hh,dilationL2Factor_eq hh]
  have hEstimate := hN sigma hSigma hSmall _ _ hDU hDV
  rw [hDiff] at hEstimate
  unfold actualUnrescaledSobolevMap
  rw [←map_sub,actual_scaled_norm_inverse_dilation hh]
  calc
    _ ≤ h^((n:ℝ)/2)*(L*sigma*(h^(-(n:ℝ)/2)*scaledHilbertNorm h (U-V))) :=
      mul_le_mul_of_nonneg_left hEstimate (Real.rpow_nonneg hh.le _)
    _ = _ := by
      dsimp [sigma]
      have hp : h^((n:ℝ)/2)*h^(-(n:ℝ)/2)=1 := by
        rw [←Real.rpow_add hh,show (n:ℝ)/2+(-(n:ℝ)/2)=0 by ring,Real.rpow_zero]
      calc
        _ = (h^((n:ℝ)/2)*h^(-(n:ℝ)/2))*
            (L*h^(-(n:ℝ)/2)*(scaledHilbertNorm h U+scaledHilbertNorm h V)*
              scaledHilbertNorm h (U-V)) := by ring
        _ = _ := by rw [hp,one_mul]

end WeightedCalderon.Semiclassical
end
