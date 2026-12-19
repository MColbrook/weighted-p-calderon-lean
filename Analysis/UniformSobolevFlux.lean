module

public import SobolevFluxModel

/-!
# Uniform Sobolev relative-flux estimate with actual coefficient graphs

The scalar reaction and its literal-power agreement ball are constructed.
One constant and one correction radius work for every actual W^{k,infinity}
coefficient tuple in the displayed common norm bound. This is an actual
Sobolev estimate, not a supplied nonlinear-estimate field. Identification
with each geometric coefficient family is a separate application.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k m : ℕ} [NeZero n]

local instance uniformScalarEndNormedAddCommGroup :
    NormedAddCommGroup (WholeHk n k →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance uniformScalarEndNormedSpace :
    NormedSpace ℝ (WholeHk n k →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedSpace

local instance uniformVectorRowNormedAddCommGroup :
    NormedAddCommGroup ((Fin m → WholeHk n k) →L[ℝ] WholeHk n k) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin m → WholeHk n k)
    (F := WholeHk n k) (σ₁₂ := RingHom.id ℝ))

local instance uniformVectorRowNormedSpace :
    NormedSpace ℝ ((Fin m → WholeHk n k) →L[ℝ] WholeHk n k) :=
  ContinuousLinearMap.toNormedSpace


local instance uniformVectorBilinearNormedAddCommGroup :
    NormedAddCommGroup ((Fin m → WholeHk n k) →L[ℝ]
      (Fin m → WholeHk n k) →L[ℝ] WholeHk n k) := by
  convert! (ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Fin m → WholeHk n k)
    (F := (Fin m → WholeHk n k) →L[ℝ] WholeHk n k) (σ₁₂ := RingHom.id ℝ))
  all_goals try exact uniformVectorRowNormedSpace
  all_goals rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem exists_uniform_powerFlux_sobolev_estimate
    (hk : (n : ℝ) < 2 * (k : ℝ)) (r D : ℝ) (hD : 0 ≤ D) :
    ∃ f : ℝ → ℝ, ∃ hf : ContDiff ℝ ∞ f, ∃ hf0 : f 0 = 0,
      ∃ δpower C δ : ℝ, 0 < δpower ∧ δpower ≤ 1 ∧ 0 ≤ C ∧
        0 < δ ∧ δ ≤ 1 ∧
        (∀ W : WholeHk n k, ‖W‖ ≤ δpower →
          baseRepresentative (scalarSobolevReaction hk f hf hf0 W) =ᵐ[volume]
            (fun x => (1 + baseRepresentative W x) ^ r - 1)) ∧
        ∀ (q : Fin m → WholeTop n k) (g a : WholeTop n k),
          (∀ i, ‖q i‖ ≤ D) → ‖g‖ ≤ D → ‖a‖ ≤ D →
          (∀ U : Fin m → WholeHk n k, ‖U‖ ≤ δ →
            ‖sobolevSquareIncrement hk q g U‖ ≤ δpower) ∧
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ U V : Fin m → WholeHk n k,
            ‖U‖ ≤ ρ → ‖V‖ ≤ ρ → ∀ i : Fin m,
            ‖sobolevFluxRemainderComponent hk f hf hf0 r q g a U i -
              sobolevFluxRemainderComponent hk f hf hf0 r q g a V i‖ ≤
                C * ρ * ‖U - V‖ := by
  obtain ⟨f, hf, hf0, hd, δpower, Cq, CL, hpower, hpower1, hCq, hCL,
    hagree, hquad, hlip⟩ := exists_powerSobolevReaction hk r
  obtain ⟨B, hB1, hS, hM, hbudget⟩ :=
    exists_uniform_sobolevFlux_operator_budget (m := m) hk D hD
  have hB : 0 ≤ B := zero_le_one.trans hB1
  let K := 4 * B ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := B * (B * CL * K ^ 2 + 2 * B ^ 2 * (CL + |r|) * K +
    2 * |r| * B ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := min 1 (δpower / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hpower (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : K * δ ≤ δpower := by
    have hh : δ * (K + 1) ≤ δpower :=
      (le_div_iff₀ (show 0 < K + 1 by linarith)).mp (min_le_right _ _)
    nlinarith
  refine ⟨f, hf, hf0, δpower, C, δ, hpower, hpower1, hC, hδ, hδ1, hagree, ?_⟩
  intro q g a hq hg ha
  obtain ⟨hQ, hG, hA, hrows⟩ := hbudget q g a hq hg ha
  constructor
  · intro U hU
    have hboundU : ‖sobolevSquareIncrement hk q g U‖ ≤ K * ‖U‖ := by
      simpa only [K, sobolevSquareIncrement] using!
        quadraticIncrement_norm_bound (X := Fin m → WholeHk n k) (H := WholeHk n k)
          (sobolevVectorSquare (n := n) (k := k) (m := m) hk)
          (sobolevVectorCross (n := n) (k := k) (m := m) q) (wkMultiplication k g)
          B hB hS hQ hG U (hU.trans hδ1)
    exact hboundU.trans ((mul_le_mul_of_nonneg_left hU hK).trans hδK)
  · intro ρ hρ hρδ U V hU hV i
    have hρ1 : ρ ≤ 1 := hρδ.trans hδ1
    have hsmall : K * ρ ≤ 1 :=
      ((mul_le_mul_of_nonneg_left hρδ hK).trans hδK).trans hpower1
    have hN : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        ∀ W Z : WholeHk n k, ‖W‖ ≤ τ → ‖Z‖ ≤ τ →
        ‖reactionRemainder (scalarSobolevReaction hk f hf hf0) r W -
          reactionRemainder (scalarSobolevReaction hk f hf hf0) r Z‖ ≤
            CL * τ * ‖W - Z‖ := hlip
    simpa only [C, K, sobolevFluxRemainderComponent] using!
      relativeFluxRemainderModel_lipschitz (X := Fin m → WholeHk n k) (H := WholeHk n k) (scalarSobolevReaction hk f hf hf0)
        r CL B hCL hB (scalarSobolevReaction_zero hk f hf hf0) hN
        (sobolevVectorSquare (n := n) (k := k) (m := m) hk) (sobolevVectorCross (n := n) (k := k) (m := m) q)
        (wkMultiplication k g) (wkMultiplication k a) (wkMultiplication k (q i))
        (ContinuousLinearMap.proj i) (multiplication hk)
        hS hQ hG hA (hrows i).1 (hrows i).2 hM
        ρ hρ hρ1 hsmall U V hU hV


end

end WeightedCalderon.Nonlinear
