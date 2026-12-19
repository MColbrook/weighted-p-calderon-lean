module

public import UniformFamilyRegularity
public import NativeInnerH1
public import NativeCaccioppoliCutoff
public import NativeBaseLocalization
public import InteriorEstimateGeometry

/-!
# Actual weak states of the uniformly controlled source family

The abbreviation is the literal H1/H10 weak equation for minus the
nondivergence operator, with the original forcing sign retained.
Restriction and low-order control are consequences of this equation.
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

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

abbrev FamilyWeak (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) : Prop :=
  IsInteriorWeakFullDivergenceSolution
    (fun i j ↦ (s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) []))
    (nativeDivergenceDrift (Ω := Ω) (s : ℝ)
      (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))))
    (-restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) [])) (-f) u

theorem familyWeak_restrict (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (hN : IsOpen N) (hNΩ : N ⊆ Ω) (f : DerivLp n 2 Ω) (u : H¹(Ω)) (hu : FamilyWeak W s f u) :
    FamilyWeak W s (restrictDerivLp hNΩ f) (restrictCLM hN.measurableSet hNΩ u) := by
  have hcomp (q : DerivLp n ∞ univ) :
      restrictDerivLp hNΩ (restrictDerivLp (subset_univ Ω) q) = restrictDerivLp (subset_univ N) q :=
    DFunLike.congr_fun (restrictDerivLp_comp hNΩ (subset_univ Ω)) q
  have hd : (fun j ↦ restrictDerivLp hNΩ
      (nativeDivergenceDrift (Ω := Ω) (s : ℝ)
        (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) j)) =
      nativeDivergenceDrift (Ω := N) (s : ℝ)
        (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) := by
    funext j
    change restrictDerivLp hNΩ ((s : ℝ) ^ 2 •
      (∑ i, restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) [i])) -
      (s : ℝ) • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inl j)) [])) =
      (s : ℝ) ^ 2 • (∑ i, restrictDerivLp (subset_univ N) (W.jets s (.inr (.inr (i,j))) [i])) -
        (s : ℝ) • restrictDerivLp (subset_univ N) (W.jets s (.inr (.inl j)) [])
    simp only [map_sub, map_smul, map_sum, hcomp]
  simpa only [map_smul, map_neg, hcomp, hd] using hu.restrict hN hNΩ

theorem cutoff_mul_ae_of_local_ae (hN : MeasurableSet N) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ N) (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfg : f =ᵐ[domainMeasure n N] g) :
    (fun x ↦ ψ.toFun x * f x) =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * g x) := by
  have hg : ∀ᵐ x ∂domainMeasure n univ, x ∈ N → f x = g x := by
    simpa only [domainMeasure, Measure.restrict_univ] using (ae_restrict_iff' hN).mp hfg
  filter_upwards [hg] with x hx
  by_cases hxN : x ∈ N
  · rw [hx hxN]
  · have hz : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxN (hψ ht))
    rw [hz, zero_mul, zero_mul]

def uniformFamilyH1Constant (W : UniformEllipticFamily n) (I : InteriorEstimateGeometry n Ω)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ I.outerSet) : ℝ :=
  globalH1CutoffConstant I.outer_open ψ hψ W.budget (((n : ℝ) + 1) * W.budget) W.budget
    ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ (nativePartialTopSum Ω I.outer) W.floor

set_option maxHeartbeats 1500000 in
theorem uniformFamily_h1_cutoff (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (I : InteriorEstimateGeometry n Ω) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ I.outerSet)
    (s : SmallParameter W.radius) (f : DerivLp n 2 Ω) (u : H¹(Ω)) (hu : FamilyWeak W s f u) :
    ∃ U : H¹(univ),
      baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * baseRepresentative u x) ∧
      scaledGraphSum (s : ℝ) U ≤ uniformFamilyH1Constant W I ψ hψ *
        (‖f‖ + ‖wkpBaseCoordinateCLM u‖) := by
  let uN := restrictCLM I.outer_open.measurableSet I.outer_subset u
  let U := nativeGlobalH1Cutoff I.outer_open ψ hψ uN
  have hb : baseRepresentative U =ᵐ[domainMeasure n univ]
      (fun x ↦ ψ.toFun x * baseRepresentative u x) := by
    apply (nativeGlobalH1Cutoff_base_ae I.outer_open ψ hψ uN).trans
    apply cutoff_mul_ae_of_local_ae I.outer_open.measurableSet ψ hψ
    exact restrictCLM_apply_ae I.outer_open.measurableSet I.outer_subset u (baseIndex n 1)
  refine ⟨U, hb, ?_⟩
  have he := native_global_cutoff_h1_estimate hΩ I.outer_open I.outer_subset (s : ℝ)
    s.property.1 (s.property.2.trans W.radius_le_one) _ _ _ W.floor W.floor_pos
    (uniformFamily_scaled_principal_elliptic W s Ω) I.outer I.outer_support I.outer_one
    W.budget (((n : ℝ) + 1) * W.budget) W.budget
    ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ (nativePartialTopSum Ω I.outer)
    W.budget_nonneg (mul_nonneg (by positivity) W.budget_nonneg) W.budget_nonneg
    (norm_nonneg _) (nativePartialTopSum_nonneg _ _) (uniformFamily_principal_bound W s Ω)
    (uniformFamily_drift_bound W s Ω) (by simpa only [norm_neg] using uniformFamily_potential_bound W s Ω)
    le_rfl (norm_partialTestFunctionLpTop_le_sum _ _) (-f) u hu ψ hψ
  simpa only [norm_neg, uniformFamilyH1Constant, U, uN] using he

end WeightedCalderon.Friedrichs
