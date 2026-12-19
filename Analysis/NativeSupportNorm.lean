module

public import NativeTestRestriction
public import TestJetNorms
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Actual whole-space jet norms from a domain containing the support

Every classical derivative of a compact test has support in the original
support. Restriction therefore preserves its exact L2 norm. An actual
Sobolev graph with the same base has the same rows by weak derivative
uniqueness, connecting local H2 control to the genuine whole-space scaled
norm without discarding its base or first derivative rows.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem norm_domainJetRow_eq (hΩ : MeasurableSet Ω)
    (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) (α : List (Fin n)) :
    ‖domainJetRow Ω α φ‖ = ‖nativeTestJetLinear α φ‖ := by
  have hn : (nativeTestJetLinear α φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv α φ.toFun := by
    rw [nativeTestJetLinear_eq]
    exact testJetLp_ae (asGlobalTest φ) α
  have hind : Ω.indicator (PDE.iteratedPartialDeriv α φ.toFun) = PDE.iteratedPartialDeriv α φ.toFun := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      symm
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact hx (hφ ((SobolevSpace.tsupport_iteratedPartialDeriv_subset_tsupport α φ.toFun) ht))
  have he : eLpNorm (PDE.iteratedPartialDeriv α φ.toFun) 2 volume =
      eLpNorm (PDE.iteratedPartialDeriv α φ.toFun) 2 (volume.restrict Ω) := by
    calc
      _ = eLpNorm (Ω.indicator (PDE.iteratedPartialDeriv α φ.toFun)) 2 volume := by rw [hind]
      _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (domainJetRow_ae α φ), eLpNorm_congr_ae hn]
  simp only [domainMeasure, Measure.restrict_univ]
  exact congrArg ENNReal.toReal he.symm

theorem domainJetRow_eq_canonical_coordinate (k : ℕ) (φ : NativeTest n) (d : DerivIndex n k) :
    domainJetRow Ω d.toList φ =
      (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) φ :
        WkpAmbientOn n k 2 Ω) d := by
  apply Lp.ext
  exact (domainJetRow_ae d.toList φ).trans
    (globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) φ d).symm

theorem scaledNativeTestSum_eq_localGraphSum (hΩ : MeasurableSet Ω)
    (h : ℝ) (k : ℕ) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω) :
    scaledNativeTestSum h k φ = scaledGraphSum h
      (globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) φ) := by
  unfold scaledNativeTestSum scaledGraphSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [← domainJetRow_eq_canonical_coordinate, norm_domainJetRow_eq hΩ φ hφ]

theorem scaledNativeTestSum_eq_graphSum_of_base_ae
    (hΩ : IsOpen Ω) (h : ℝ) (k : ℕ) (φ : NativeTest n) (hφ : tsupport φ.toFun ⊆ Ω)
    (W : WkpSpaceOn n k 2 Ω)
    (hW : baseRepresentative W =ᵐ[domainMeasure n Ω] φ.toFun) :
    scaledNativeTestSum h k φ = scaledGraphSum h W := by
  have heq : W = globalTestFunctionToWkpOn (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) φ := by
    apply wkpBaseCoordinateCLM_injective hΩ
    apply Lp.ext
    have hb := globalTestFunctionToWkpOn_coordinate_ae (n := n) (k := k) (p := (2 : ENNReal)) (Ω := Ω) φ (baseIndex n k)
    simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hb
    exact hW.trans hb.symm
  rw [heq]
  exact scaledNativeTestSum_eq_localGraphSum hΩ.measurableSet h k φ hφ

end WeightedCalderon.Friedrichs
