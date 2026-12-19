module

public import NativeVectorPrimitiveSobolev
public import NativeLowerTailHeight

/-!
# Actual superlinear lower-set measure decay from bounded flux primitives

The true negative-tail cutoff Sobolev estimate and the genuine actual
lower-set height give the literal q/2 recurrence. Only the original weak
PDE, actual lower ellipticity and actual H1 primitive row identities and
bounds enter; no matrix upper bound or desired recurrence is assumed.
Author: Codex AI; reused actual Sobolev, indicator
comparison and real-power conversion are attributed in their sources.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_uniform_vector_primitive_lower_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ S : ℝ,0 < S ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (A : Fin n → Fin n → DerivLp n ∞ V) (α : ℝ),AEUniformlyElliptic A α →
      ∀ (F : Fin n → DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V),
      (∀ v : H10SpaceOn n V,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ ν μ : ℝ,ν < μ → -1 ≤ μ → (∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 V) (β : DerivLp n ∞ V) (k : Fin n),
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      ∀ C M : ℝ,0 ≤ C → 0 ≤ M →
      (∀ i,∀ᵐ x ∂domainMeasure n V,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C) →
      (∀ j,∀ᵐ x ∂domainMeasure n V,‖F j x‖ ≤ M) →
      ∀ O : Set (EuclideanSpace ℝ (Fin n)),MeasurableSet O →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V),
      (∀ x ∈ O,η.toFun x=1) →
      (domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν}) ≤
        ((S^2*nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ μ k η/α^2)/(μ-ν)^2)^(q.toReal/2)*
          ((domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ})^(q.toReal/2) := by
  obtain ⟨S,hS,hSob⟩ := exists_uniform_vector_primitive_negative_tail_sobolev_measure_bound hWb hq2 hq
  refine ⟨S,hS,?_⟩
  intro V hV hVW A α hA F u hu ν μ hνμ hμ hlower H β k hRow C M hC hM hH hf O hO η hη hone
  obtain ⟨hmem,hSq⟩ := hSob V hVW A α hA F u hu μ hμ hlower H β k hRow C M hC hM hH hf η hη
  have hHeight := native_lower_tail_measure_height_bound hq2 hqtop u ν μ hνμ O hO η hη hone hmem
  let a := (domainMeasure n V).real (O ∩ {x | wkpBaseCoordinateCLM u x < ν})
  let e := (domainMeasure n V).real {x | wkpBaseCoordinateCLM u x < μ}
  let B := S^2*nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ μ k η/α^2
  have hαsq : 0 < α^2 := sq_pos_of_pos hA.1
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (sq_nonneg _)
    (nativeVectorPrimitiveCutoffBudget_nonneg hA.1.le hC hM (norm_nonneg β) hμ k η)) (sq_nonneg α)
  have hMul := (mul_le_mul_of_nonneg_left hHeight (sq_nonneg α)).trans hSq
  have hBound : (μ-ν)^2*a^(2/q.toReal) ≤ B*e := by
    calc
      _ ≤ S^2*nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ μ k η*e/α^2 :=
        (le_div_iff₀ hαsq).mpr (by
          calc
            (μ-ν)^2*a^(2/q.toReal)*α^2=α^2*((μ-ν)^2*a^(2/q.toReal)) := mul_comm _ _
            _ ≤ S^2*nativeVectorPrimitiveCutoffBudget (V := V) α C M ‖β‖ μ k η*e := hMul)
      _ = B*e := by dsimp only [B]; ring
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans_le hq2)
  exact superlinear_measure_bound_of_height_rpow measureReal_nonneg measureReal_nonneg hB
    (sub_pos.mpr hνμ) (ENNReal.toReal_pos hq0 hqtop) hBound


end WeightedCalderon.CriticalRegularity
