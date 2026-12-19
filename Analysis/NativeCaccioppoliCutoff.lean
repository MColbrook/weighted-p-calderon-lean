module

public import NativeScaledH1Cutoff
public import ScaledH1Estimate

/-!
# Uniform full semiclassical H1 bound for a true localized weak solution

The interior scaled Caccioppoli estimate is derived from the actual weak
equation, then the actual global compact H1 graph is formed. This is the
initial order needed for the higher localization induction; no gradient
or local H1 norm estimate is supplied as a premise.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

def globalH1CutoffConstant (hN : IsOpen N) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ N)
    (K B C Q P κ : ℝ) : ℝ :=
  (Fintype.card (DerivIndex n 1) : ℝ) *
    (‖testFunctionLpTop (n := n) (Ω := N) ψ‖ +
      ‖cutoffH1ToH10 hN ψ hψ‖ * (1 + n * caccioppoliBudget n K B C Q P κ))

theorem native_global_cutoff_h1_estimate
    (hΩ : IsOpen Ω) (hN : IsOpen N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Fin n → Fin n → DerivLp n ∞ Ω) (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (κ : ℝ) (hκ : 0 < κ) (ha : AEUniformlyElliptic a (h ^ 2 * κ))
    (η : NativeTest n) (hη : tsupport η.toFun ⊆ Ω) (hηone : ∀ x ∈ N, η.toFun x = 1)
    (K B C Q P : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖a i j‖ ≤ h ^ 2 * K) (hBB : ∀ i, ‖b i‖ ≤ h * B) (hCC : ‖c‖ ≤ C)
    (hQQ : ‖testFunctionLpTop (n := n) (Ω := Ω) η‖ ≤ Q)
    (hPP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) η i‖ ≤ P)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) (hu : IsInteriorWeakFullDivergenceSolution a b c f u)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ N) :
    scaledGraphSum h (nativeGlobalH1Cutoff hN ψ hψ (restrictCLM hN.measurableSet hNΩ u)) ≤
      globalH1CutoffConstant hN ψ hψ K B C Q P κ * (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  have hH1 := scaled_interior_h1_estimate hΩ h hh hh1 a b c κ hκ ha η hη
    N hN.measurableSet hNΩ hηone K B C Q P hK hB hC hQ hP hAK hBB hCC hQQ hPP f u hu
  let uN := restrictCLM hN.measurableSet hNΩ u
  let R := ‖f‖ + ‖wkpBaseCoordinateCLM u‖
  have hbase : ‖wkpBaseCoordinateCLM uN‖ ≤ R := by
    rw [wkpBaseCoordinateCLM_restrictCLM]
    exact (norm_restrictDerivLp_le hNΩ _).trans (le_add_of_nonneg_left (norm_nonneg f))
  have hnorm := nativeGlobalH1Cutoff_scaled_norm hN h hh.le ψ hψ uN
  apply hnorm.trans
  calc
    _ ≤ (Fintype.card (DerivIndex n 1) : ℝ) *
        (‖testFunctionLpTop (n := n) (Ω := N) ψ‖ * R +
          ‖cutoffH1ToH10 hN ψ hψ‖ * ((1 + n * caccioppoliBudget n K B C Q P κ) * R)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hbase (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hH1 (norm_nonneg (cutoffH1ToH10 hN ψ hψ)))) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [globalH1CutoffConstant, R]; ring

end WeightedCalderon.Friedrichs
