module

public import LinearizedTestEquation
public import PDE.Elliptic.Regularity.Interior.DivergenceForm.Smooth

/-! Smooth local representatives for the actual Frechet linearized
weighted p-Laplace operator. The coefficient graphs and their ellipticity
are constructed from the stated noncritical bands. The literal compact
test equation is converted to the full Sobolev weak equation by density,
then the proved PDEAtlas interior regularity theorem supplies smoothness.
No regularity conclusion or matrix/PDE realization is a structure field.
Reuse: PDEAtlas interior higher-order/Morrey regularity, Apache-2.0.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem exists_smooth_representative_of_tested_tensor
    (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (F : DerivLp n 2 V) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hF : (F : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f)
    (u : H¹(V))
    (htest : ∀ φ : TestFunctionOn n V,
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) =
        ∫ x, F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n V) :
    ∃ v : Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v V ∧
      v =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM u : Space n → ℝ) := by
  let A := coefficientLp V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi
  have hArep (i j : Fin n) : (A i j : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n V] coefficient p γ a i j :=
    coefficientLp_ae V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi i j
  have hu := interior_weak_of_tested_tensor hV p γ a A hArep F u htest
  have hz (w : DerivLp n 2 V) : (0 : DerivLp n ∞ V) • w = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [norm_zero, zero_mul] using Lp.norm_smul_le (0 : DerivLp n ∞ V) w
  have hfull : IsInteriorWeakFullDivergenceSolution A (fun _ => 0) 0 F u := by
    rw [isInteriorWeakFullDivergenceSolution_iff]
    simpa only [interiorLowerOrderOperator_apply, hz, Finset.sum_const_zero,
      zero_add, sub_zero] using hu
  apply exists_smoothRepresentative_of_interior_full_solution hV A (fun _ => 0) 0 F
    (coefficient p γ a) (fun _ _ => 0) (fun _ => 0) f
  · intro i j
    exact coefficient_contDiffOn V hV p γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) i j
  · intro i
    exact contDiffOn_const
  · exact contDiffOn_const
  · exact hf
  · exact hArep
  · intro i
    exact Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V)
  · exact Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V)
  · exact hF
  · exact coefficientLp_elliptic V hV p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi hp
  · exact hfull

end WeightedCalderon.LinearizedLocal

end
