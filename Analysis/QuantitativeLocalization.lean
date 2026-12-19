module

public import Mathlib

public import PDE.Elliptic.Regularity.Localization.CutoffEquation.WeakEquation
public import PDE.Elliptic.Regularity.Localization.CutoffEquation.ZeroBoundaryCutoff
public import PDE.Spaces.Sobolev.Localization.Cutoff.FirstOrderBounds
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-!
# Quantitative actual cutoff forcing

The cutoff and coefficient multipliers act on genuine H1 graphs. Their
actual derivatives give the commutator forcing in L2, so the forcing
bound follows from operator norms, rather than a postulated regularity
estimate. The exact weak-equation algebra adapts PDEAtlas Team,
CutoffEquation/WeakEquation.lean (Apache-2.0, immutable vendor pin).
Author of this quantitative adaptation: Codex AI.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

def derivativeCutoff (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (i : Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) ρ

theorem derivativeCutoff_apply (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (i : Fin n) :
    (derivativeCutoff ρ i : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ PDE.iteratedPartialDeriv [i] ρ.toFun x := by
  funext x
  change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) ρ :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) x = _
  rw [_root_.TestFunction.lineDerivCLM_apply_of_le (by simp),
    (ρ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  rfl

theorem testFunctionLpTop_derivativeCutoff
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (i : Fin n) :
    testFunctionLpTop (n := n) (Ω := Ω) (derivativeCutoff ρ i) =
      partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i := by
  apply Lp.ext
  filter_upwards [testFunctionLpTop_apply_ae (n := n) (Ω := Ω) (derivativeCutoff ρ i),
    partialTestFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ i] with x hx hy
  rw [hx, hy]
  exact congrFun (derivativeCutoff_apply ρ i) x

theorem cutoffCLM_base_Lp
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (u : H¹(Ω)) :
    wkpBaseCoordinateCLM (cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ u) =
      testFunctionLpTop (n := n) (Ω := Ω) ρ • wkpBaseCoordinateCLM u := by
  apply Lp.ext
  filter_upwards [cutoffCLM_base_apply_ae (n := n) (p := 2) (Ω := Ω) ρ u,
    testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ,
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testFunctionLpTop (n := n) (Ω := Ω) ρ)
      (wkpBaseCoordinateCLM u)] with x hx hy hz
  change ((cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ u : WkpAmbientOn n 1 2 Ω)
    (baseIndex n 1) : EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hx, hz, Pi.smul_apply', smul_eq_mul, hy]
  rfl

theorem multiplierCLM_base_Lp (hΩ : IsOpen Ω) (A : W^{1,∞}(Ω)) (u : H¹(Ω)) :
    wkpBaseCoordinateCLM (w1TopMultiplierCLM hΩ A u) =
      (A : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) • wkpBaseCoordinateCLM u := by
  change w1TopMultiplierAmbient A (u : WkpAmbientOn n 1 2 Ω) (baseIndex n 1) = _
  exact w1TopMultiplierAmbient_base A (u : WkpAmbientOn n 1 2 Ω)

def cutoffForcingConstant (hΩ : IsOpen Ω)
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (‖partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i‖ +
      ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ *
        w1TopMultiplierNormBound n)

theorem cutoffForcingConstant_nonneg (hΩ : IsOpen Ω)
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) : 0 ≤ cutoffForcingConstant hΩ ρ := by
  unfold cutoffForcingConstant
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) w1TopMultiplierNormBound_nonneg)

theorem exists_localized_principal_solution_with_norm
    (hΩ : IsOpen Ω) (A : Fin n → Fin n → W^{1,∞}(Ω))
    (u : H¹(Ω)) (f : DerivLp n 2 Ω)
    (hu : IsInteriorWeakDivergenceSolution
      (fun i j ↦ (A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1)) f u)
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hρΩ : tsupport ρ.toFun ⊆ Ω)
    (D : ℝ) (hD : 0 ≤ D) (hA : ∀ i j, ‖A i j‖ ≤ D) :
    ∃ g : DerivLp n 2 Ω,
      IsWeakDivergenceSolution
        (fun i j ↦ (A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1)) g
        (cutoffH1ToH10 hΩ ρ hρΩ u) ∧
      ‖g‖ ≤ ‖testFunctionLpTop (n := n) (Ω := Ω) ρ‖ * ‖f‖ +
        cutoffForcingConstant hΩ ρ * D * ‖u‖ := by
  classical
  let a : Fin n → Fin n → DerivLp n ∞ Ω := fun i j ↦
    (A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1)
  let r := testFunctionLpTop (n := n) (Ω := Ω) ρ
  let dr := fun i ↦ partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i
  let u0 := wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) u
  let du := fun i ↦ wkpCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) (singleDerivIndex n i) u
  let Q : Fin n → H¹(Ω) := fun i ↦ ∑ j : Fin n,
    cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j) (w1TopMultiplierCLM hΩ (A i j) u)
  let dq := fun i ↦ wkpCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Ω) (singleDerivIndex n i) (Q i)
  have hQbase (i : Fin n) : wkpBaseCoordinateCLM (Q i) = ∑ j : Fin n, dr j • (a i j • u0) := by
    dsimp only [Q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cutoffCLM_base_Lp, multiplierCLM_base_Lp, testFunctionLpTop_derivativeCutoff]
  have hQweak (i : Fin n) : HasWeakDerivativeOn (n := n) Ω [i]
      ((∑ j : Fin n, dr j • (a i j • u0) : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      (dq i : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [← hQbase i]
    simpa only [dq, wkpCoordinateCLM_apply, wkpBaseCoordinateCLM_apply, singleDerivIndex_toList] using
      (Q i).property (singleDerivIndex n i)
  let drift : DerivLp n 2 Ω := ∑ i : Fin n, ∑ j : Fin n, dr i • (a i j • du j)
  let g : DerivLp n 2 Ω := r • f - drift - ∑ i : Fin n, dq i
  have hw : IsWeakDivergenceSolution a g (cutoffH1ToH10 hΩ ρ hρΩ u) := by
    apply (isWeakSolution_iff_isWeakDivergenceSolution hΩ a g (cutoffH1ToH10 hΩ ρ hρΩ u)).1
    intro v
    let v0 := baseCoordCLM (n := n) (Ω := Ω) v
    let dv := fun i ↦ derivCoordCLM (n := n) (Ω := Ω) i v
    let rv := cutoffH10 hΩ ρ v
    have hv := hu.2 rv
    change (∑ i : Fin n, ∑ j : Fin n, inner ℝ (a i j • du j) (derivCoordCLM i rv)) = inner ℝ f (baseCoordCLM rv) at hv
    have hrb : baseCoordCLM rv = r • v0 := baseCoordCLM_cutoffH10 hΩ ρ v
    have hrd (i : Fin n) : derivCoordCLM i rv = r • dv i + dr i • v0 := derivCoordCLM_cutoffH10 hΩ ρ v i
    simp only [hrb, hrd, inner_add_right, ← inner_lpSMul_left_eq_right, Finset.sum_add_distrib] at hv
    have hpair (i : Fin n) : ∑ j, inner ℝ (a i j • (dr j • u0)) (dv i) = -inner ℝ (dq i) v0 := by
      have hc (j : Fin n) : a i j • (dr j • u0) = dr j • (a i j • u0) := lpSMul_top_top_two_comm _ _ _
      simp only [hc, ← sum_inner]
      exact weakDerivative_integrationByParts_H10 i _ (dq i) (hQweak i) v
    have hc (i j : Fin n) : a i j • (r • du j) = r • (a i j • du j) := lpSMul_top_top_two_comm _ _ _
    have hwd (j : Fin n) : derivCoordCLM j (cutoffH1ToH10 hΩ ρ hρΩ u) = r • du j + dr j • u0 :=
      derivCoordCLM_cutoffH1ToH10 hΩ ρ hρΩ u j
    change (∑ i : Fin n, ∑ j : Fin n, inner ℝ (a i j • derivCoordCLM j (cutoffH1ToH10 hΩ ρ hρΩ u)) (dv i)) = inner ℝ g v0
    simp only [hwd, MeasureTheory.Lp.add_smul, inner_add_left, Finset.sum_add_distrib,
      hpair, hc, g, inner_sub_left, drift, sum_inner, Finset.sum_neg_distrib]
    linarith
  refine ⟨g, hw, ?_⟩
  have hdu (j : Fin n) : ‖du j‖ ≤ ‖u‖ := wkpCoordinateCLM_norm_le _ _
  have ha (i j : Fin n) : ‖a i j‖ ≤ D := (PiLp.norm_apply_le (A i j : WkpAmbientOn n 1 ∞ Ω) _).trans (hA i j)
  have hterm (i j : Fin n) : ‖dr i • (a i j • du j)‖ ≤ ‖dr i‖ * D * ‖u‖ := by
    calc
      _ ≤ ‖dr i‖ * (‖a i j‖ * ‖du j‖) := (Lp.norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (Lp.norm_smul_le _ _) (norm_nonneg _))
      _ ≤ ‖dr i‖ * (D * ‖u‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i j) (hdu j) (norm_nonneg _) hD) (norm_nonneg _)
      _ = _ := by ring
  have hqt (i j : Fin n) :
      ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j) (w1TopMultiplierCLM hΩ (A i j) u)‖ ≤
        ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * w1TopMultiplierNormBound n * D * ‖u‖ := by
    calc
      _ ≤ ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * ‖w1TopMultiplierCLM hΩ (A i j) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * (w1TopMultiplierNormBound n * ‖A i j‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_w1TopMultiplierCLM_apply_le hΩ (A i j) u) (ContinuousLinearMap.opNorm_nonneg _)
      _ = (‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * w1TopMultiplierNormBound n) * (‖A i j‖ * ‖u‖) := by ring
      _ ≤ (‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * w1TopMultiplierNormBound n) * (D * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _))
          (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) w1TopMultiplierNormBound_nonneg)
      _ = _ := by ring
  have hdq (i : Fin n) : ‖dq i‖ ≤ ∑ j : Fin n,
      ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * w1TopMultiplierNormBound n * D * ‖u‖ :=
    (wkpCoordinateCLM_norm_le _ (Q i)).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hqt i j))
  calc
    ‖g‖ ≤ ‖r • f - drift‖ + ‖∑ i : Fin n, dq i‖ := norm_sub_le _ _
    _ ≤ ‖r • f‖ + ‖drift‖ + ‖∑ i : Fin n, dq i‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖r‖ * ‖f‖ + (∑ i : Fin n, ∑ j : Fin n, ‖dr i‖ * D * ‖u‖) +
        ∑ i : Fin n, ∑ j : Fin n,
          ‖cutoffCLM (n := n) (p := 2) (Ω := Ω) (derivativeCutoff ρ j)‖ * w1TopMultiplierNormBound n * D * ‖u‖ := by
      gcongr
      · exact Lp.norm_smul_le _ _
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j))
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdq i)
    _ = _ := by simp only [cutoffForcingConstant, r, dr, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add]; ring

end WeightedCalderon.Friedrichs
