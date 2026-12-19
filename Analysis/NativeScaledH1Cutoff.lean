module

public import NativeScaledGraphAlgebra
public import QuantitativeLocalization
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero

/-!
# Actual compact global H1 graph with a full semiclassical bound

A true H1 state is multiplied by a fixed interior cutoff and extended by
zero through H10. The base L2 term is retained separately from h times
the ordinary H1 norm. This supplies the starting order of the localized
inverse induction after the proved scaled Caccioppoli estimate is used.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def nativeGlobalH1Cutoff (hΩ : IsOpen Ω) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω)
    (u : H¹(Ω)) : H¹(ℝ^n) :=
  ZeroTrace.zeroExtendH10 hΩ.measurableSet (cutoffH1ToH10 hΩ ψ hψ u)

theorem nativeGlobalH1Cutoff_base (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (u : H¹(Ω)) :
    wkpBaseCoordinateCLM (nativeGlobalH1Cutoff hΩ ψ hψ u) =
      Extension.Lp.zeroExtendLp hΩ.measurableSet
        (testFunctionLpTop (n := n) (Ω := Ω) ψ • wkpBaseCoordinateCLM u) := by
  change (ZeroTrace.zeroExtendH10 hΩ.measurableSet (cutoffH1ToH10 hΩ ψ hψ u) :
    WkpAmbientOn n 1 2 univ) (baseIndex n 1) = _
  rw [ZeroTrace.zeroExtendH10_apply_coe, ZeroTrace.zeroExtendAmbient_apply]
  change Extension.Lp.zeroExtendLp hΩ.measurableSet (baseCoordCLM (cutoffH1ToH10 hΩ ψ hψ u)) = _
  rw [baseCoordCLM_cutoffH1ToH10]

theorem nativeGlobalH1Cutoff_scaled_norm
    (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 ≤ h) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) (u : H¹(Ω)) :
    scaledGraphSum h (nativeGlobalH1Cutoff hΩ ψ hψ u) ≤
      (Fintype.card (DerivIndex n 1) : ℝ) *
        (‖testFunctionLpTop (n := n) (Ω := Ω) ψ‖ * ‖wkpBaseCoordinateCLM u‖ +
          ‖cutoffH1ToH10 hΩ ψ hψ‖ * (h * ‖u‖)) := by
  let U := nativeGlobalH1Cutoff hΩ ψ hψ u
  let R := ‖testFunctionLpTop (n := n) (Ω := Ω) ψ‖ * ‖wkpBaseCoordinateCLM u‖
  let M := ‖cutoffH1ToH10 hΩ ψ hψ‖ * (h * ‖u‖)
  have hR : 0 ≤ R := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbase : ‖wkpBaseCoordinateCLM U‖ ≤ R := by
    rw [nativeGlobalH1Cutoff_base, Extension.Lp.norm_zeroExtendLp]
    exact Lp.norm_smul_le _ _
  have hnorm : h * ‖U‖ ≤ M := by
    change h * ‖ZeroTrace.zeroExtendH10 hΩ.measurableSet (cutoffH1ToH10 hΩ ψ hψ u)‖ ≤ _
    rw [ZeroTrace.norm_zeroExtendH10]
    exact (mul_le_mul_of_nonneg_left ((cutoffH1ToH10 hΩ ψ hψ).le_opNorm u) hh).trans_eq (by dsimp only [M]; ring)
  have hM : 0 ≤ M := (mul_nonneg hh (norm_nonneg U)).trans hnorm
  have hrow (d : DerivIndex n 1) : h ^ d.toList.length * ‖wkpCoordinateCLM d U‖ ≤ R + M := by
    rcases d.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
    · simpa only [baseIndex_toList, List.length_nil, pow_zero, one_mul, wkpBaseCoordinateCLM_apply,
        wkpCoordinateCLM_apply] using hbase.trans (by linarith)
    · simp only [singleDerivIndex_toList, List.length_singleton, pow_one]
      exact ((mul_le_mul_of_nonneg_left (wkpCoordinateCLM_norm_le _ U) hh).trans hnorm).trans (by linarith)
  unfold scaledGraphSum
  exact (Finset.sum_le_sum fun d _ ↦ hrow d).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R, M])

end WeightedCalderon.Friedrichs
