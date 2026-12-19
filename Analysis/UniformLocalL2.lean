module

public import UniformLocalRegularity
public import UniformFamilyAdjoint
public import NativeL2CutoffOperator

/-!
# Uniform interior estimates for the original L2 inverse on local Hk data

The forcing is arbitrary in H^k of the outer domain. The original L2
solution is upgraded from its actual adjoint equation. The final statement
identifies its actual H^(k+2) restriction on every relatively compact
inner open set and proves the full scaled C/h estimate.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem uniformFamily_L2_local_all_orders (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (F : WkpSpaceOn n k 2 Ω) (u : DerivLp n 2 Ω),
      FamilyAdjointEquation W s u (wkpBaseCoordinateCLM F) →
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * u x) ∧
        scaledGraphSum (s : ℝ) U ≤ C * (scaledGraphSum (s : ℝ) F + ‖u‖) := by
  obtain ⟨I, hψI⟩ := exists_interiorEstimateGeometry hΩ ψ hψ
  obtain ⟨C, hC, hreg⟩ := uniformFamily_interior_local_all_orders W I.outer_open μ k ψ
    (hψI.trans I.inner_subset)
  refine ⟨C, hC, ?_⟩
  intro s F u heq
  obtain ⟨v, hbase, hv⟩ := exists_inner_H1_fullWeak_of_native_adjoint_L2 hΩ.measurableSet
    I.outer_open I.outer_subset (s : ℝ) s.property.1
    (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s)
    (fun i j ↦ W.graph s (.inr (.inr (i,j))))
    (fun i j ↦ (uniformFamily_baseJet_eq W s _).symm)
    (fun i j ↦ (uniformFamily_firstJet_eq W s _ j).symm) (W.elliptic s)
    u (wkpBaseCoordinateCLM F) heq I.outer I.outer_support I.outer_one
  let FN := restrictCLM I.outer_open.measurableSet I.outer_subset F
  have hvweak : FamilyWeak W s (wkpBaseCoordinateCLM FN) v := by
    rw [wkpBaseCoordinateCLM_restrictCLM]
    exact hv
  obtain ⟨U, hU, hUnorm⟩ := hreg s FN v hvweak
  have hbaseclass : wkpBaseCoordinateCLM v = restrictDerivLp I.outer_subset u :=
    Lp.ext (hbase.trans (restrictDerivLp_apply_ae I.outer_subset u).symm)
  have hvnorm : ‖wkpBaseCoordinateCLM v‖ ≤ ‖u‖ := by
    rw [hbaseclass]
    exact norm_restrictDerivLp_le I.outer_subset u
  refine ⟨U, hU.trans (cutoff_mul_ae_of_local_ae I.outer_open.measurableSet ψ
    (hψI.trans I.inner_subset) _ _ hbase), ?_⟩
  exact hUnorm.trans (mul_le_mul_of_nonneg_left (add_le_add
    (scaledGraphSum_restrict_le I.outer_open.measurableSet I.outer_subset s.property.1.le F) hvnorm) hC)

set_option maxHeartbeats 1500000 in
theorem uniformFamily_local_L2_cutoff_inverse_bound (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω)
    (CI : ℝ) (hCI : 0 ≤ CI)
    (R : SmallParameter W.radius → (DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω))
    (hRnorm : ∀ s, ‖R s‖ ≤ CI / (s : ℝ))
    (hReq : ∀ s f, FamilyAdjointEquation W s (R s f) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (F : WkpSpaceOn n k 2 Ω),
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ]
          (fun x ↦ ψ.toFun x * R s (wkpBaseCoordinateCLM F) x) ∧
        scaledGraphSum (s : ℝ) U ≤ C / (s : ℝ) * scaledGraphSum (s : ℝ) F := by
  obtain ⟨CL, hCL, hreg⟩ := uniformFamily_L2_local_all_orders W hΩ μ k ψ hψ
  refine ⟨CL * (1 + CI), mul_nonneg hCL (by linarith), ?_⟩
  intro s F
  obtain ⟨U, hU, hUnorm⟩ := hreg s F (R s (wkpBaseCoordinateCLM F)) (hReq s _)
  have hRN : ‖R s (wkpBaseCoordinateCLM F)‖ ≤ CI / (s : ℝ) * scaledGraphSum (s : ℝ) F :=
    ((R s).le_opNorm _).trans (mul_le_mul (hRnorm s)
      (norm_base_le_scaledGraphSum s.property.1.le F) (norm_nonneg _) (div_nonneg hCI s.property.1.le))
  have hcoef : 1 + CI / (s : ℝ) ≤ (1 + CI) / (s : ℝ) := by
    have hi : 1 ≤ 1 / (s : ℝ) := (le_div_iff₀ s.property.1).mpr
      (by simpa using s.property.2.trans W.radius_le_one)
    calc
      _ ≤ 1 / (s : ℝ) + CI / (s : ℝ) := add_le_add hi le_rfl
      _ = _ := by ring
  refine ⟨U, hU, ?_⟩
  calc
    _ ≤ CL * (scaledGraphSum (s : ℝ) F + CI / (s : ℝ) * scaledGraphSum (s : ℝ) F) :=
      hUnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hRN) hCL)
    _ = CL * ((1 + CI / (s : ℝ)) * scaledGraphSum (s : ℝ) F) := by ring
    _ ≤ CL * (((1 + CI) / (s : ℝ)) * scaledGraphSum (s : ℝ) F) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoef (scaledGraphSum_nonneg s.property.1.le F)) hCL
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem uniformFamily_local_L2_inverse_estimate (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ Ω) (CI : ℝ) (hCI : 0 ≤ CI)
    (R : SmallParameter W.radius → (DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω))
    (hRnorm : ∀ s, ‖R s‖ ≤ CI / (s : ℝ))
    (hReq : ∀ s f, FamilyAdjointEquation W s (R s f) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (F : WkpSpaceOn n k 2 Ω),
      ∃ U : WkpSpaceOn n (k + 2) 2 V,
        baseRepresentative U =ᵐ[domainMeasure n V]
          (R s (wkpBaseCoordinateCLM F) : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        scaledGraphSum (s : ℝ) U ≤ C / (s : ℝ) * scaledGraphSum (s : ℝ) F := by
  obtain ⟨ψ, hψ, hψone, -, -⟩ := TestFunction.exists_eq_one_on_compact hΩ hVc hVΩ
  obtain ⟨C, hC, hreg⟩ := uniformFamily_local_L2_cutoff_inverse_bound W hΩ μ k ψ hψ CI hCI R hRnorm hReq
  refine ⟨C, hC, ?_⟩
  intro s F
  obtain ⟨U, hU, hUnorm⟩ := hreg s F
  refine ⟨restrictCLM hV.measurableSet (subset_univ V) U, ?_,
    (scaledGraphSum_restrict_le hV.measurableSet (subset_univ V) s.property.1.le U).trans hUnorm⟩
  have hb := ae_mono (domainMeasure_le (subset_univ V)) hU
  filter_upwards [hb, ae_restrict_mem hV.measurableSet,
    restrictCLM_apply_ae hV.measurableSet (subset_univ V) U (baseIndex n (k + 2))] with x hx hxV hr
  change baseRepresentative (restrictCLM hV.measurableSet (subset_univ V) U) x = baseRepresentative U x at hr
  change baseRepresentative (restrictCLM hV.measurableSet (subset_univ V) U) x = _
  rw [hr, hx, hψone x (subset_closure hxV), one_mul]

end WeightedCalderon.Friedrichs
