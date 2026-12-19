module

public import UniformEllipticFamily
public import NativeGraphAdjointBridge
public import ScaledEllipticity

/-!
# Uniform native coefficient bounds from the actual coefficient family

These are consequences of actual graph rows and bounded class norms.
The constants are independent of the member of the small-parameter family.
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

variable {n : ℕ} (W : UniformEllipticFamily n) (s : SmallParameter W.radius)

set_option backward.isDefEq.respectTransparency false

theorem uniformFamily_baseJet_eq (t : FullLinearCoefficientIndex n) :
    W.jets s t [] = wkpBaseCoordinateCLM (W.graph s t) :=
  fullCoefficient_jet_base_eq_graph (W.coefficient s) (W.graph s) (W.graph_rows s)
    (W.jets s) (W.jets_rows s) t

theorem uniformFamily_firstJet_eq (t : FullLinearCoefficientIndex n) (i : Fin n) :
    W.jets s t [i] = wkpCoordinateCLM (singleDerivIndex n i) (W.graph s t) :=
  fullCoefficient_jet_first_eq_graph (W.coefficient s) (W.graph s) (W.graph_rows s)
    (W.jets s) (W.jets_rows s) t i

theorem uniformFamily_graph_base_ae (t : FullLinearCoefficientIndex n) :
    (wkpBaseCoordinateCLM (W.graph s t) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      W.coefficient s t := by
  simpa only [wkpBaseCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv] using
    W.graph_rows s t (baseIndex n 1)

theorem uniformFamily_drift_eq (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nativeDivergenceDrift (Ω := Ω) (s : ℝ)
      (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) =
        fun j ↦ restrictDerivLp (subset_univ Ω) (nativeFullLinearDrift (s : ℝ) (W.graph s) j) := by
  funext j
  simp only [nativeDivergenceDrift, nativeFullLinearDrift, map_sub, map_smul, map_sum]
  simp_rw [uniformFamily_baseJet_eq W s, uniformFamily_firstJet_eq W s]

theorem uniformFamily_drift_bound (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    ‖nativeDivergenceDrift (Ω := Ω) (s : ℝ)
      (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) j‖ ≤
        (s : ℝ) * (((n : ℝ) + 1) * W.budget) := by
  rw [uniformFamily_drift_eq W s Ω]
  exact (norm_restrictDerivLp_le (subset_univ Ω) _).trans
    (nativeFullLinearDrift_norm_le (s : ℝ) s.property.1 (W.graph s) W.budget
      (W.base_bound s) (W.graph_bound s) j)

theorem uniformFamily_potential_bound (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ‖restrictDerivLp (subset_univ Ω) (W.jets s (.inl ()) [])‖ ≤ W.budget := by
  rw [uniformFamily_baseJet_eq W s]
  exact (norm_restrictDerivLp_le (subset_univ Ω) _).trans (W.base_bound s _)

theorem uniformFamily_principal_elliptic (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    AEUniformlyElliptic
      (fun i j ↦ restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) [])) W.floor := by
  simp_rw [uniformFamily_baseJet_eq W s]
  refine ⟨W.floor_pos, ?_⟩
  filter_upwards [ae_mono (domainMeasure_le (subset_univ Ω)) (W.elliptic s).2,
    ae_all_iff.2 (fun i : Fin n ↦ ae_all_iff.2 (fun j : Fin n ↦
      restrictDerivLp_apply_ae (subset_univ Ω) (wkpBaseCoordinateCLM (W.graph s (.inr (.inr (i,j)))))))] with x hx hcoeff
  intro ξ
  simpa only [hcoeff] using hx ξ

theorem uniformFamily_scaled_principal_elliptic (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    AEUniformlyElliptic
      (fun i j ↦ (s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω)
        (W.jets s (.inr (.inr (i,j))) [])) ((s : ℝ) ^ 2 * W.floor) :=
  aeUniformlyElliptic_pos_smul _ (uniformFamily_principal_elliptic W s Ω) (pow_pos s.property.1 2)

theorem uniformFamily_principal_bound (Ω : Set (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    ‖(s : ℝ) ^ 2 • restrictDerivLp (subset_univ Ω) (W.jets s (.inr (.inr (i,j))) [])‖ ≤
      (s : ℝ) ^ 2 * W.budget := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), uniformFamily_baseJet_eq W s]
  exact mul_le_mul_of_nonneg_left
    ((norm_restrictDerivLp_le (subset_univ Ω) _).trans (W.base_bound s _)) (sq_nonneg _)

end WeightedCalderon.Friedrichs
