module

public import UniformFamilyBounds
public import NativeHigherRegularity

/-!
# Qualitative higher graphs for genuine members of the coefficient family

The forcing is an actual Sobolev graph and the state satisfies the literal
native weak equation. Smooth representatives and ellipticity are derived
from the coefficient family. No higher-regularity certificate is an input.
No uniform norm estimate is asserted in this qualitative lemma.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem uniformFamily_drift_ae (W : UniformEllipticFamily n) (s : SmallParameter W.radius) (j : Fin n) :
    (nativeDivergenceDrift (Ω := Ω) (s : ℝ)
      (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) j :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      (fun x ↦ (s : ℝ) ^ 2 * (∑ i, PDE.partialDeriv i (W.coefficient s (.inr (.inr (i,j)))) x) -
        (s : ℝ) * W.coefficient s (.inr (.inl j)) x) := by
  rw [uniformFamily_drift_eq W s Ω]
  apply (restrictDerivLp_apply_ae (subset_univ Ω) _).trans
  apply ae_mono (domainMeasure_le (subset_univ Ω))
  exact nativeFullLinearDrift_ae (s : ℝ) (W.graph s) (W.coefficient s)
    (fun t d ↦ by simpa only [domainMeasure, Measure.restrict_univ] using W.graph_rows s t d) j

theorem uniformFamily_exists_high_cutoff (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (m : ℕ) (hΩ : IsOpen Ω) (G : WkpSpaceOn n m 2 univ) (u : H¹(Ω))
    (hu : IsInteriorWeakFullDivergenceSolution
      (fun i j ↦ (s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []))
      (nativeDivergenceDrift (Ω := Ω) (s : ℝ)
        (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))))
      (-restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) []))
      (-restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ U : WkpSpaceOn n (m + 2) 2 univ,
      baseRepresentative U =ᵐ[domainMeasure n univ]
        (fun x ↦ ψ.toFun x * baseRepresentative u x) := by
  let a := fun i j x ↦ (s : ℝ) ^ 2 * W.coefficient s (.inr (.inr (i,j))) x
  let b := fun j x ↦ (s : ℝ) ^ 2 * (∑ i, PDE.partialDeriv i (W.coefficient s (.inr (.inr (i,j)))) x) -
    (s : ℝ) * W.coefficient s (.inr (.inl j)) x
  let c := fun x ↦ -W.coefficient s (.inl ()) x
  have ha (i j : Fin n) : ContDiff ℝ (m + 1) (a i j) := by
    exact (contDiff_const.mul (W.smooth s _)).of_le (by exact_mod_cast le_top)
  have hb (j : Fin n) : ContDiff ℝ (m + 1) (b j) := by
    have hsum : ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ ∑ i, PDE.partialDeriv i (W.coefficient s (.inr (.inr (i,j)))) x) :=
      ContDiff.sum (fun i _ ↦ (W.smooth s _).partialDeriv i)
    exact ((contDiff_const.mul hsum).sub (contDiff_const.mul (W.smooth s _))).of_le
      (by exact_mod_cast le_top)
  have hc : ContDiff ℝ (m + 1) c := (W.smooth s (.inl ())).neg.of_le (by exact_mod_cast le_top)
  have hArep (i j : Fin n) :
      (((s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []) : DerivLp n ∞ Ω) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] a i j := by
    filter_upwards [Lp.coeFn_smul ((s : ℝ) ^ 2)
      (restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) [])),
      restrictDerivLp_apply_ae (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []),
      ae_mono (domainMeasure_le (subset_univ Ω)) (W.jets_rows s (.inr (.inr (i,j))) [])] with x hx hy hz
    rw [hx]
    change (s : ℝ) ^ 2 * restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []) x = a i j x
    rw [hy, hz]
    rfl
  have hCrep : ((-restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) []) : DerivLp n ∞ Ω) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] c := by
    filter_upwards [Lp.coeFn_neg (restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) [])),
      restrictDerivLp_apply_ae (subset_univ Ω) (W.jets s (.inl ()) []),
      ae_mono (domainMeasure_le (subset_univ Ω)) (W.jets_rows s (.inl ()) [])] with x hx hy hz
    rw [hx]
    change -restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) []) x = _
    rw [hy, hz]
    rfl
  let F : WkpSpaceOn n m 2 Ω := -restrictCLM hΩ.measurableSet (subset_univ Ω) G
  have hF : wkpBaseCoordinateCLM F = -restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G) := by
    simp only [F, map_neg, wkpBaseCoordinateCLM_restrictCLM]
  apply exists_whole_cutoff_higherOrder_of_fullWeak m hΩ
    (fun i j ↦ (s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []))
    (nativeDivergenceDrift (Ω := Ω) (s : ℝ)
      (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))))
    (-restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) [])) a b c
    (fun i j ↦ (ha i j).contDiffOn) (fun j ↦ (hb j).contDiffOn) hc.contDiffOn hArep
    (fun j ↦ uniformFamily_drift_ae W s j) hCrep (uniformFamily_scaled_principal_elliptic W s Ω) F u
  · simpa only [hF] using hu
  · exact hψ

end WeightedCalderon.Friedrichs
