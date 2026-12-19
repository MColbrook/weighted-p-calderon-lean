module

public import NativeSuperlevelHeight

/-!
# Actual superlinear higher-superlevel measure decay

The genuine changed-coefficient weak test, bounded scalar load, bounded
state, and true positive-part cutoff give the complete measure recurrence.
The forcing-height term is retained. The power is the actual q/2, which
is strictly greater than one whenever the chosen Sobolev gain q exceeds
two. Constants are chosen before every subdomain in a fixed bounded set.
No measure recurrence, tail bound or Sobolev estimate is an input.
Author: Codex AI; reuse the native Sobolev and Lp
indicator proofs in NativeBoundedSuperlevelSobolev and LpSuperlevelMeasure.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def nativeSuperlevelCutoffBudget {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (α Λ M H k : ℝ) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) : ℝ :=
  (8*(∑ i : Fin n,∑ _j : Fin n,Λ*‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
    2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*(H-k)^2+
    4*α*‖testFunctionLpTop (Ω := V) η‖^2*M*(H-k)

theorem nativeSuperlevelCutoffBudget_nonneg {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α Λ M H k : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (hk : k ≤ H)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) :
    0 ≤ nativeSuperlevelCutoffBudget (V := V) α Λ M H k η := by
  dsimp only [nativeSuperlevelCutoffBudget]
  positivity

theorem exists_uniform_bounded_superlevel_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ A B : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∀ (f : DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V), IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n V, ‖f x‖ ≤ M) →
      ∀ H k h : ℝ, k < h → k ≤ H →
      (∀ᵐ x ∂domainMeasure n V, wkpBaseCoordinateCLM u x ≤ H) →
      (∀ i j, ∀ᵐ x ∂domainMeasure n V,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) →
      ∀ (O : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet O →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      (∀ x ∈ O, η.toFun x=1) →
      (domainMeasure n V).real (O ∩ {x | h < wkpBaseCoordinateCLM u x}) ≤
        ((C^2*nativeSuperlevelCutoffBudget (V := V) α Λ M H k η/α^2)/(h-k)^2)^(q.toReal/2)*
          ((domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x})^(q.toReal/2) := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_bounded_superlevel_sobolev_measure_bound hWb hq2 hq hα hΛ
  refine ⟨C,hC,?_⟩
  intro V hV hVW A B hBnorm hBell f u hu M hM hf H k h hkh hk hupper hmatch O hO η hη hone
  obtain ⟨hmem,hs⟩ := hSob V hVW A B hBnorm hBell f u hu M hM hf H k hk hupper hmatch η hη
  have hheight := native_superlevel_measure_height_bound hq2 hqtop u k h hkh O hO η hη hone hmem
  let a := (domainMeasure n V).real (O ∩ {x | h < wkpBaseCoordinateCLM u x})
  let e := (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x}
  let D := C^2*nativeSuperlevelCutoffBudget (V := V) α Λ M H k η/α^2
  have hαsq : 0 < α^2 := sq_pos_of_pos hα
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sq_nonneg _)
    (nativeSuperlevelCutoffBudget_nonneg hα.le hM hk η)) hαsq.le
  have hmul := (mul_le_mul_of_nonneg_left hheight (sq_nonneg α)).trans hs
  have hbound : (h-k)^2*a^(2/q.toReal) ≤ D*e := by
    calc
      _ ≤ C^2*nativeSuperlevelCutoffBudget (V := V) α Λ M H k η*e/α^2 :=
        (le_div_iff₀ hαsq).mpr (by
          calc
            (h-k)^2*a^(2/q.toReal)*α^2 = α^2*((h-k)^2*a^(2/q.toReal)) := mul_comm _ _
            _ ≤ C^2*nativeSuperlevelCutoffBudget (V := V) α Λ M H k η*e := hmul)
      _ = D*e := by dsimp only [D]; ring
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  exact superlinear_measure_bound_of_height_rpow measureReal_nonneg measureReal_nonneg hD
    (sub_pos.mpr hkh) (ENNReal.toReal_pos hq0 hqtop) hbound


end WeightedCalderon.CriticalRegularity
