module

public import UniformInteriorRegularity
public import NativeL2CutoffOperator
public import UniformFamilyAdjoint

/-!
# Uniform higher regularity of the actual L2 tested solution

Only the original L2 unknown and its literal formal-adjoint test equation
are inputs. Friedrichs constructs its inner H1 graph, and the proved
uniform all-order induction then gives the actual whole-space cutoff
graph. Constants are chosen before the small parameter and the unknown.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
theorem uniformFamily_L2_cutoff_all_orders (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n k 2 univ) (u : DerivLp n 2 Ω),
      FamilyAdjointEquation W s u (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) →
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative U =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * u x) ∧
        scaledGraphSum (s : ℝ) U ≤ C * (scaledGraphSum (s : ℝ) G + ‖u‖) := by
  obtain ⟨I, hψI⟩ := exists_interiorEstimateGeometry hΩ ψ hψ
  obtain ⟨C, hC, hreg⟩ := uniformFamily_interior_all_orders W I.outer_open μ k ψ
    (hψI.trans I.inner_subset)
  refine ⟨C, hC, ?_⟩
  intro s G u heq
  obtain ⟨v, hbase, hv⟩ := exists_inner_H1_fullWeak_of_native_adjoint_L2 hΩ.measurableSet
    I.outer_open I.outer_subset (s : ℝ) s.property.1
    (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s)
    (fun i j ↦ W.graph s (.inr (.inr (i,j))))
    (fun i j ↦ (uniformFamily_baseJet_eq W s _).symm)
    (fun i j ↦ (uniformFamily_firstJet_eq W s _ j).symm) (W.elliptic s)
    u (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) heq
    I.outer I.outer_support I.outer_one
  have hcomp (q : DerivLp n 2 univ) :
      restrictDerivLp I.outer_subset (restrictDerivLp (subset_univ Ω) q) =
        restrictDerivLp (subset_univ I.outerSet) q :=
    DFunLike.congr_fun (restrictDerivLp_comp I.outer_subset (subset_univ Ω)) q
  have hvweak : FamilyWeak W s (restrictDerivLp (subset_univ I.outerSet) (wkpBaseCoordinateCLM G)) v := by
    simpa only [hcomp] using hv
  obtain ⟨U, hU, hUnorm⟩ := hreg s G v hvweak
  have hbaseclass : wkpBaseCoordinateCLM v = restrictDerivLp I.outer_subset u :=
    Lp.ext (hbase.trans (restrictDerivLp_apply_ae I.outer_subset u).symm)
  have hvnorm : ‖wkpBaseCoordinateCLM v‖ ≤ ‖u‖ := by
    rw [hbaseclass]
    exact norm_restrictDerivLp_le I.outer_subset u
  refine ⟨U, hU.trans (cutoff_mul_ae_of_local_ae I.outer_open.measurableSet ψ
    (hψI.trans I.inner_subset) _ _ hbase), ?_⟩
  exact hUnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hvnorm) hC)

set_option maxHeartbeats 2000000 in
theorem uniformFamily_L2_inverse_graph_bound (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ) (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω)
    (CI : ℝ) (hCI : 0 ≤ CI)
    (R : SmallParameter W.radius → (DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω))
    (hRnorm : ∀ s, ‖R s‖ ≤ CI / (s : ℝ))
    (hReq : ∀ s f, FamilyAdjointEquation W s (R s f) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n k 2 univ),
      ∃ U : WkpSpaceOn n (k + 2) 2 univ,
        wkpBaseCoordinateCLM U = nativeLocalizedL2Operator hΩ.measurableSet ψ (R s) G ∧
        scaledGraphSum (s : ℝ) U ≤ C / (s : ℝ) * scaledGraphSum (s : ℝ) G := by
  obtain ⟨CL, hCL, hreg⟩ := uniformFamily_L2_cutoff_all_orders W hΩ μ k ψ hψ
  refine ⟨CL * (1 + CI), mul_nonneg hCL (by linarith), ?_⟩
  intro s G
  let f := restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)
  obtain ⟨U, hU, hUnorm⟩ := hreg s G (R s f) (hReq s f)
  have hf : ‖f‖ ≤ scaledGraphSum (s : ℝ) G :=
    (norm_restrictDerivLp_le (subset_univ Ω) _).trans (norm_base_le_scaledGraphSum s.property.1.le G)
  have hRN : ‖R s f‖ ≤ CI / (s : ℝ) * scaledGraphSum (s : ℝ) G :=
    (R s).le_opNorm f |>.trans ((mul_le_mul (hRnorm s) hf (norm_nonneg _)
      (div_nonneg hCI s.property.1.le)))
  have hsmall : (s : ℝ) ≤ 1 := s.property.2.trans W.radius_le_one
  have hcoef : 1 + CI / (s : ℝ) ≤ (1 + CI) / (s : ℝ) := by
    have hi : 1 ≤ 1 / (s : ℝ) := (le_div_iff₀ s.property.1).mpr (by simpa using hsmall)
    calc
      _ ≤ 1 / (s : ℝ) + CI / (s : ℝ) := add_le_add hi le_rfl
      _ = _ := by ring
  refine ⟨U, Lp.ext (hU.trans (nativeLocalizedL2Operator_ae hΩ.measurableSet ψ hψ (R s) G).symm), ?_⟩
  calc
    _ ≤ CL * (scaledGraphSum (s : ℝ) G + CI / (s : ℝ) * scaledGraphSum (s : ℝ) G) :=
      hUnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hRN) hCL)
    _ = CL * ((1 + CI / (s : ℝ)) * scaledGraphSum (s : ℝ) G) := by ring
    _ ≤ CL * (((1 + CI) / (s : ℝ)) * scaledGraphSum (s : ℝ) G) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoef (scaledGraphSum_nonneg s.property.1.le G)) hCL
    _ = _ := by ring

end WeightedCalderon.Friedrichs
