module

public import UniformFamilyEstimate
public import UniformFamilyWeak
public import NativeEllipticLocalizedStep

/-!
# Uniform localization step with a genuine previous-order induction input

The higher graph is reconstructed by the actual weak regularity theorem.
The literal original forcing is recovered by weak uniqueness. The proved
cutoff commutator and all-order elliptic estimates then control the next
order. The previous-order input is discharged by natural-number induction
in the separate final theorem; it is not an assumed inverse certificate.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
Cutoff commutator: Codex AI.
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

set_option maxHeartbeats 3000000 in
theorem uniformFamily_order_step (W : UniformEllipticFamily n) (hΩ : IsOpen Ω)
    (μ : Approximation.Mollifier n) (k : ℕ)
    (previous : ∀ θ : NativeTest n, tsupport θ.toFun ⊆ Ω →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n k 2 univ) (u : H¹(Ω)),
        FamilyWeak W s (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u →
        ∃ Z : WkpSpaceOn n (k + 1) 2 univ,
          baseRepresentative Z =ᵐ[domainMeasure n univ] (fun x ↦ θ.toFun x * baseRepresentative u x) ∧
          scaledGraphSum (s : ℝ) Z ≤ D * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖))
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : SmallParameter W.radius) (G : WkpSpaceOn n k 2 univ) (u : H¹(Ω)),
      FamilyWeak W s (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u →
      ∃ Z : WkpSpaceOn n (k + 2) 2 univ,
        baseRepresentative Z =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * baseRepresentative u x) ∧
        scaledGraphSum (s : ℝ) Z ≤ C * (scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖) := by
  obtain ⟨I, hψI⟩ := exists_interiorEstimateGeometry hΩ ψ hψ
  obtain ⟨D, hD, hprevious⟩ := previous I.outer I.outer_support
  let Qc := cutoffForcingScaledConstant n k ψ
  let Rc := cutoffCommutatorScaledConstant n k ψ (W.cap k)
  let Ec := ‖testJetTop (asGlobalTest ψ) []‖ * ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖
  let C := uniformFamilyEstimateConstant W I k * (Qc + Rc * D + Ec)
  have hQc : 0 ≤ Qc := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (compactTopJetSum_nonneg _ _)
  have hRc : 0 ≤ Rc := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (W.cap_nonneg k)) (compactTopJetSum_nonneg _ _)))
  have hEc : 0 ≤ Ec := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (uniformFamilyEstimateConstant_nonneg W I k)
    (add_nonneg (add_nonneg hQc (mul_nonneg hRc hD)) hEc)
  refine ⟨C, hC, ?_⟩
  intro s G u hu
  let X := scaledGraphSum (s : ℝ) G + ‖wkpBaseCoordinateCLM u‖
  have hX : 0 ≤ X := add_nonneg (scaledGraphSum_nonneg s.property.1.le G) (norm_nonneg _)
  have hGX : scaledGraphSum (s : ℝ) G ≤ X := le_add_of_nonneg_right (norm_nonneg _)
  have huX : ‖wkpBaseCoordinateCLM u‖ ≤ X := le_add_of_nonneg_left (scaledGraphSum_nonneg s.property.1.le G)
  obtain ⟨U, hU⟩ := uniformFamily_exists_high_cutoff W s k hΩ G u hu I.outer I.outer_support
  obtain ⟨Z, hZ, hZnorm⟩ := hprevious s G u hu
  have hUZ : lowerOrderCLM (by omega : k + 1 ≤ k + 2) U = Z := by
    apply wkpBaseCoordinateCLM_injective isOpen_univ
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    exact Lp.ext (hU.trans hZ.symm)
  have hprev : scaledGraphSum (s : ℝ) (lowerOrderCLM (by omega : k + 1 ≤ k + 2) U) ≤ D * X := by
    rw [hUZ]
    exact hZnorm
  have hbaseU : ‖wkpBaseCoordinateCLM U‖ ≤
      ‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ * ‖wkpBaseCoordinateCLM u‖ :=
    native_high_cutoff_base_norm hΩ I.outer I.outer_support u U hU
  have hUN : baseRepresentative U =ᵐ[domainMeasure n I.outerSet] baseRepresentative u := by
    have hl := ae_mono (domainMeasure_le (subset_univ I.outerSet)) hU
    filter_upwards [hl, ae_restrict_mem I.outer_open.measurableSet] with x hx hxN
    rw [hx, I.outer_one x hxN, one_mul]
  let uN := restrictCLM I.outer_open.measurableSet I.outer_subset u
  have hbaseN : baseRepresentative U =ᵐ[domainMeasure n I.outerSet] baseRepresentative uN :=
    hUN.trans (restrictCLM_apply_ae I.outer_open.measurableSet I.outer_subset u (baseIndex n 1)).symm
  have hcomp (q : DerivLp n 2 univ) :
      restrictDerivLp I.outer_subset (restrictDerivLp (subset_univ Ω) q) =
        restrictDerivLp (subset_univ I.outerSet) q :=
    DFunLike.congr_fun (restrictDerivLp_comp I.outer_subset (subset_univ Ω)) q
  have huN := familyWeak_restrict W s I.outer_open I.outer_subset
    (restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM G)) u hu
  simp only [hcomp] at huN
  dsimp only [FamilyWeak] at huN
  have hdrift : (fun j ↦ restrictDerivLp (subset_univ I.outerSet)
      (nativeDivergenceDrift (Ω := univ) (s : ℝ)
        (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) j)) =
      nativeDivergenceDrift (Ω := I.outerSet) (s : ℝ)
        (fun i j ↦ W.jets s (.inr (.inr (i,j)))) (fun j ↦ W.jets s (.inr (.inl j))) := by
    funext j
    change restrictDerivLp (subset_univ I.outerSet) ((s : ℝ) ^ 2 •
      (∑ i, restrictDerivLp (subset_univ univ) (W.jets s (.inr (.inr (i,j))) [i])) -
      (s : ℝ) • restrictDerivLp (subset_univ univ) (W.jets s (.inr (.inl j)) [])) =
      (s : ℝ) ^ 2 • (∑ i, restrictDerivLp (subset_univ I.outerSet) (W.jets s (.inr (.inr (i,j))) [i])) -
        (s : ℝ) • restrictDerivLp (subset_univ I.outerSet) (W.jets s (.inr (.inl j)) [])
    simp only [map_sub, map_smul, map_sum, restrictDerivLp_univ_eq]
  have hEq := native_cutoff_original_data_equation μ (s : ℝ) k I.outer_open
    (W.coefficient s) (W.smooth s) (W.jets s) (W.jets_rows s) G uN
    (by simpa only [map_smul, map_neg, restrictDerivLp_univ_eq, hdrift] using huN) U hbaseN ψ (hψI.trans I.inner_subset)
  let P := nativeSobolevWordOperator (s : ℝ) k (W.coefficient s) (W.smooth s)
    (W.jets s) (W.jets_rows s) fullLinearDerivativeWord fullLinearDerivativeWord_length
  let V := nativeCompactMultiplier (k + 2) ψ U
  let Rop := nativeSobolevCutoffCommutator (s : ℝ) k (W.coefficient s) (W.smooth s)
    (W.jets s) (W.jets_rows s) ψ
  let L := lowerOrderCLM (by omega : k + 1 ≤ k + 2) U
  have hQ : scaledGraphSum (s : ℝ) (nativeCompactMultiplier k ψ G) ≤ Qc * scaledGraphSum (s : ℝ) G :=
    nativeCompactMultiplier_scaled_norm μ (s : ℝ) s.property.1.le
      (s.property.2.trans W.radius_le_one) k ψ G
  have hR : scaledGraphSum (s : ℝ) (Rop L) ≤ Rc * (D * X) := by
    exact (nativeSobolevCutoffCommutator_scaled_norm μ (s : ℝ) s.property.1.le
      (s.property.2.trans W.radius_le_one) k (W.coefficient s) (W.smooth s) (W.jets s)
      (W.jets_rows s) ψ (W.cap k) (W.cap_nonneg k) (W.scaled_jets s k) L).trans
        (mul_le_mul_of_nonneg_left hprev hRc)
  have hRs : scaledGraphSum (s : ℝ) ((s : ℝ) • Rop L) ≤ Rc * D * X := by
    rw [scaledGraphSum_smul, abs_of_pos s.property.1]
    calc
      _ ≤ (s : ℝ) * (Rc * (D * X)) := mul_le_mul_of_nonneg_left hR s.property.1.le
      _ ≤ 1 * (Rc * (D * X)) := mul_le_mul_of_nonneg_right
        (s.property.2.trans W.radius_le_one) (mul_nonneg hRc (mul_nonneg hD hX))
      _ = _ := by ring
  have hPV : scaledGraphSum (s : ℝ) (P V) ≤ (Qc + Rc * D) * X := by
    change scaledGraphSum (s : ℝ) (P (nativeCompactMultiplier (k + 2) ψ U)) ≤ _
    rw [hEq]
    calc
      _ ≤ scaledGraphSum (s : ℝ) (nativeCompactMultiplier k ψ G) +
          scaledGraphSum (s : ℝ) ((s : ℝ) • Rop L) := scaledGraphSum_add_le s.property.1.le _ _
      _ ≤ Qc * scaledGraphSum (s : ℝ) G + Rc * D * X := add_le_add hQ hRs
      _ ≤ Qc * X + Rc * D * X := add_le_add (mul_le_mul_of_nonneg_left hGX hQc) le_rfl
      _ = _ := by ring
  have hVbase : ‖wkpBaseCoordinateCLM V‖ ≤ Ec * X := by
    have hb : ‖wkpBaseCoordinateCLM V‖ ≤
        ‖testJetTop (asGlobalTest ψ) []‖ * ‖wkpBaseCoordinateCLM U‖ := by
      dsimp only [V, nativeCompactMultiplier]
      rw [nativeSobolevMultiplier_base, nativeCoefficientGraph_base]
      exact Lp.norm_smul_le _ _
    calc
      _ ≤ ‖testJetTop (asGlobalTest ψ) []‖ *
          (‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ * ‖wkpBaseCoordinateCLM u‖) :=
        hb.trans (mul_le_mul_of_nonneg_left hbaseU (norm_nonneg _))
      _ ≤ ‖testJetTop (asGlobalTest ψ) []‖ *
          (‖testFunctionLpTop (n := n) (Ω := Ω) I.outer‖ * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huX (norm_nonneg _)) (norm_nonneg _)
      _ = Ec * X := by dsimp only [Ec]; ring
  have hV : baseRepresentative V =ᵐ[domainMeasure n univ] (fun x ↦ ψ.toFun x * baseRepresentative u x) :=
    (nativeCompactMultiplier_base_ae ψ U).trans
      (cutoff_mul_ae_of_local_ae I.outer_open.measurableSet ψ (hψI.trans I.inner_subset) _ _ hUN)
  refine ⟨V, hV, ?_⟩
  calc
    _ ≤ uniformFamilyEstimateConstant W I k *
        (scaledGraphSum (s : ℝ) (P V) + ‖wkpBaseCoordinateCLM V‖) :=
      uniformFamily_cutoff_all_orders W hΩ I μ k ψ hψI s U
    _ ≤ uniformFamilyEstimateConstant W I k * ((Qc + Rc * D) * X + Ec * X) :=
      mul_le_mul_of_nonneg_left (add_le_add hPV hVbase) (uniformFamilyEstimateConstant_nonneg W I k)
    _ = C * X := by dsimp only [C]; ring

end WeightedCalderon.Friedrichs
