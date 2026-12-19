module

public import Proof.CalderonPatch.PointwiseSmoothFamilyJets
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual compact-kernel potentials have continuous finite-jet evaluation

An integrable kernel column on the fixed compact source support gives a genuine
continuous linear point evaluation for the actual integral potential. If these
actual potentials are smooth on an open observation set, the pinned uniform
boundedness argument gives continuous second-jet evaluation and a bound by
finitely many fixed-support test seminorms. No native inverse regularity record,
global positive metric, assumed jet bound or jet-spanning conclusion is used.

Proof reuse: OpenAICalderon, BSD-3-Clause, immutable commit
606ebcb3305a1780744151f8455e6ab81243e8fc,
Proof/CalderonPatch/GreenKernelJetBound.lean (order-zero integral estimate) and
PointwiseSmoothFamilyJets.lean (proved derivative uniform boundedness).
This Euclidean compact-source interface is new work by Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {m : ℕ}

local notation "Y" => CalderonN.X (m+1)

/-- The literal compact-source potential, with the original kernel unchanged. -/
def compactKernelPotential (K : Compacts Y) (G : Y × Y → ℝ)
    (f : 𝓓_{K}(Y, ℝ)) (x : Y) : ℝ :=
  ∫ y in (K : Set Y), G (x,y) * f y

theorem compact_kernel_potential_integrable
    (K : Compacts Y) (G : Y × Y → ℝ) (x : Y)
    (hG : IntegrableOn (fun y ↦ G (x,y)) (K : Set Y))
    (f : 𝓓_{K}(Y, ℝ)) :
    IntegrableOn (fun y ↦ G (x,y) * f y) (K : Set Y) :=
  hG.mul_continuousOn f.contDiff.continuous.continuousOn K.isCompact

theorem compact_kernel_potential_eq_integral
    (K : Compacts Y) (G : Y × Y → ℝ)
    (f : 𝓓_{K}(Y, ℝ)) (x : Y) :
    compactKernelPotential K G f x = ∫ y, G (x,y) * f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hy (f.tsupport_subset ht)),
    mul_zero]

/-- Every actual point evaluation is continuous for the fixed-support topology;
the explicit bound uses only the genuine L1 column norm and order-zero seminorm. -/
theorem exists_compact_kernel_evaluation
    (K : Compacts Y) (G : Y × Y → ℝ) (x : Y)
    (hG : IntegrableOn (fun y ↦ G (x,y)) (K : Set Y)) :
    ∃ L : 𝓓_{K}(Y, ℝ) →L[ℝ] ℝ,
      ∀ f, L f = compactKernelPotential K G f x := by
  let L : 𝓓_{K}(Y, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ compactKernelPotential K G f x
      map_add' := by
        intro f g
        change (∫ y in (K : Set Y), G (x,y) * (f y + g y)) = _
        simp_rw [mul_add]
        exact integral_add
          (compact_kernel_potential_integrable K G x hG f)
          (compact_kernel_potential_integrable K G x hG g)
      map_smul' := by
        intro c f
        change (∫ y in (K : Set Y), G (x,y) * (c * f y)) =
          c * ∫ y in (K : Set Y), G (x,y) * f y
        calc
          _ = ∫ y in (K : Set Y), c * (G (x,y) * f y) := by
            apply integral_congr_ae
            filter_upwards with y
            ring
          _ = _ := integral_const_mul _ _ }
  let B : ℝ := ∫ y in (K : Set Y), ‖G (x,y)‖
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  have hNorm (f : 𝓓_{K}(Y, ℝ)) : ‖L f‖ ≤ B * N[ℝ]_{K,0} f := by
    change ‖∫ y in (K : Set Y), G (x,y) * f y‖ ≤ B * N[ℝ]_{K,0} f
    rw [mul_comm B, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hG.norm.const_mul _)
    filter_upwards with y
    rw [norm_mul, mul_comm (N[ℝ]_{K,0} f)]
    exact mul_le_mul_of_nonneg_left
      (ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ) (norm_nonneg _)
  have hc := WithSeminorms.continuous_normedSpace_rng ℝ
    (ContDiffMapSupportedIn.withSeminorms ℝ Y ℝ ⊤ K) L
    ⟨{0}, ⟨B,hB⟩, fun f ↦ by
      rw [Finset.sup_singleton]
      exact hNorm f⟩
  exact ⟨⟨L,hc⟩, fun _ ↦ rfl⟩

/-- Smoothness of the actual integral potentials, together with the preceding
proved continuous point evaluations, yields continuous genuine second jets. -/
theorem exists_compact_kernel_second_jet_evaluation
    (K : Compacts Y) (G : Y × Y → ℝ)
    {U : Set Y} (hU : IsOpen U)
    (hG : ∀ x ∈ U, IntegrableOn (fun y ↦ G (x,y)) (K : Set Y))
    (hSmooth : ∀ f, ContDiffOn ℝ ∞ (compactKernelPotential K G f) U)
    {x : Y} (hx : x ∈ U) :
    ∃ L : 𝓓_{K}(Y, ℝ) →L[ℝ] CalderonPatch.ScalarSecondJet (m+1),
      ∀ f, L f = CalderonPatch.smoothSecondJet hU hx
        (compactKernelPotential K G f) (hSmooth f) :=
  CalderonPatch.exists_secondJetEvaluation hU (compactKernelPotential K G)
    hSmooth (fun x hx ↦ exists_compact_kernel_evaluation K G x (hG x hx)) hx

/-- The finite-order jet bound is derived, rather than supplied as a certificate.
The finite set of orders and constant precede every smooth fixed-support source. -/
theorem exists_compact_kernel_second_jet_seminorm_bound
    (K : Compacts Y) (G : Y × Y → ℝ)
    {U : Set Y} (hU : IsOpen U)
    (hG : ∀ x ∈ U, IntegrableOn (fun y ↦ G (x,y)) (K : Set Y))
    (hSmooth : ∀ f, ContDiffOn ℝ ∞ (compactKernelPotential K G f) U)
    {x : Y} (hx : x ∈ U) :
    ∃ (orders : Finset ℕ) (B : ℝ), 0 ≤ B ∧ ∀ f : 𝓓_{K}(Y, ℝ),
      ‖CalderonPatch.smoothSecondJet hU hx
        (compactKernelPotential K G f) (hSmooth f)‖ ≤
          B * (orders.sup fun i ↦ N[ℝ]_{K,i}) f :=
  CalderonPatch.exists_secondJetEvaluation_seminorm_bound
    hU (compactKernelPotential K G) hSmooth
    (fun x hx ↦ exists_compact_kernel_evaluation K G x (hG x hx)) hx


end WeightedCalderon.GreenSource
