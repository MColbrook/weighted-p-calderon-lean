module

public import LinearizedSmoothRegularity

/-! A genuine local higher-Sobolev estimate for homogeneous states of
the actual linearized tensor, with only the original L2 value remainder.
The constant is selected before all states; the actual higher-order graph
and estimate follow from the proved PDEAtlas interior estimate. No desired
regularity or estimate is a premise. Fixed smooth/noncritical coefficient
bands remain explicit. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} {V : Set (Space n)}

 theorem full_zero_of_principal
    (A : Fin n → Fin n → DerivLp n ∞ V) (F : DerivLp n 2 V) (u : H¹(V))
    (hu : IsInteriorWeakDivergenceSolution A F u) :
    IsInteriorWeakFullDivergenceSolution A (fun _ => 0) 0 F u := by
  have hz (w : DerivLp n 2 V) : (0 : DerivLp n ∞ V) • w = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [norm_zero, zero_mul] using Lp.norm_smul_le (0 : DerivLp n ∞ V) w
  rw [isInteriorWeakFullDivergenceSolution_iff]
  simpa only [interiorLowerOrderOperator_apply, hz, Finset.sum_const_zero,
    zero_add, sub_zero] using hu

 theorem exists_homogeneous_interior_higherOrder_bound
    (k : ℕ) (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (W : Set (Space n)) (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : H¹(V),
      (∀ φ : TestFunctionOn n V,
        (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
          gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0) →
      ∃ U : WkpSpaceOn n (k+2) 2 W,
        wkpBaseCoordinateCLM U = restrictDerivLp (subset_closure.trans hWV)
          (wkpBaseCoordinateCLM u) ∧
        ‖U‖ ≤ K * ‖wkpBaseCoordinateCLM u‖ := by
  let A := coefficientLp V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi
  have hArep (i j : Fin n) : (A i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V] coefficient p γ a i j :=
    coefficientLp_ae V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j
  obtain ⟨K,hK,hest⟩ := exists_interior_higherOrder_estimate_of_contDiffOn k hV A
    (fun _ => 0) 0 (coefficient p γ a) (fun _ _ => 0) (fun _ => 0)
    (fun i j => (coefficient_contDiffOn V hV p γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) i j).of_le (by simp))
    (fun _ => contDiffOn_const) contDiffOn_const hArep
    (fun _ => Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V))
    (Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V))
    (coefficientLp_elliptic V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi hp)
    hW hWc hWV
  refine ⟨K,hK,?_⟩
  intro u htest
  have hu : IsInteriorWeakDivergenceSolution A (0 : DerivLp n 2 V) u := by
    apply interior_weak_of_tested_tensor hV p γ a A hArep 0 u
    intro φ
    rw [htest φ]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with x hx
    simp only [hx,Pi.zero_apply,zero_mul]
  have hfull := full_zero_of_principal A 0 u hu
  have hfull' : IsInteriorWeakFullDivergenceSolution A (fun _ => 0) 0
      (wkpBaseCoordinateCLM (0 : WkpSpaceOn n k 2 V)) u := by
    simpa only [map_zero] using hfull
  obtain ⟨U,hbase,hnorm⟩ := hest 0 u hfull'
  refine ⟨U,hbase,?_⟩
  simpa only [norm_zero,zero_add] using hnorm

end WeightedCalderon.LinearizedLocal

end
