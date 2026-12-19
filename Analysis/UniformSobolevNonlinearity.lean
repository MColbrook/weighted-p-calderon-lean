module

public import SobolevFluxNonlinearity

/-!
# Uniform bound for the full actual Sobolev correction nonlinearity

A single radius and a single quadratic Lipschitz constant work for every
actual coefficient graph tuple with the displayed common norm bound.
No nonlinear norm estimate, regularity conclusion or h-dependent constant
is supplied as an input. The geometric coefficient constructors separately
provide these graph bounds for the actual finite ansatz.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
theorem exists_uniform_fullSobolevNonlinearity_estimate
    (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ)) (p D : ℝ) (hD : 0 ≤ D) :
    ∃ f : ℝ → ℝ, ∃ hf : ContDiff ℝ ∞ f, ∃ hf0 : f 0 = 0,
      ∃ δpower C δ : ℝ, 0 < δpower ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ W : WholeHk n (k + 1), ‖W‖ ≤ δpower →
          baseRepresentative (scalarSobolevReaction hk f hf hf0 W) =ᵐ[volume]
            (fun x => (1 + baseRepresentative W x) ^ ((p - 2) / 2) - 1)) ∧
        ∀ (axis : Fin n) (J : Fin n → Fin n → WholeTop n (k + 1))
          (q : Fin n → WholeTop n (k + 1)) (g a w : WholeTop n (k + 1))
          (b : WholeTop n k),
          (∀ i j, ‖J i j‖ ≤ D) → (∀ i, ‖q i‖ ≤ D) →
            ‖g‖ ≤ D → ‖a‖ ≤ D → ‖w‖ ≤ D → ‖b‖ ≤ D →
          (∀ U : WholeHk n (k + 2), ‖U‖ ≤ δ →
            ‖sobolevSquareIncrement hk q g (transformedJetCLM axis J U)‖ ≤ δpower) ∧
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ U V : WholeHk n (k + 2),
            ‖U‖ ≤ ρ → ‖V‖ ≤ ρ →
            ‖fullSobolevNonlinearity hk p axis f hf hf0 J q g a w b U -
              fullSobolevNonlinearity hk p axis f hf hf0 J q g a w b V‖ ≤
                C * ρ * ‖U - V‖ := by
  obtain ⟨f, hf, hf0, δpower, Cf, δf, hpower, hpower1, hCf, hδf, hδf1,
    hagree, hflux⟩ :=
    exists_uniform_powerFlux_sobolev_estimate (m := n) hk ((p - 2) / 2) D hD
  let C1 := wkTopMultiplierNormBound n (k + 1) * D
  let C0 := wkTopMultiplierNormBound n k * D
  have hC1 : 0 ≤ C1 := mul_nonneg (wkTopMultiplierNormBound_nonneg _ _) hD
  have hC0 : 0 ≤ C0 := mul_nonneg (wkTopMultiplierNormBound_nonneg _ _) hD
  let L := 1 + 2 * (n : ℝ) * C1
  have hL : 0 < L := by dsimp [L]; positivity
  have hL0 : 0 ≤ L := hL.le
  have hcap : 2 * (n : ℝ) * C1 ≤ L := by dsimp [L]; linarith
  let Cdiv := C0 * ((n : ℝ) + |p - 1|)
  have hCdiv : 0 ≤ Cdiv := mul_nonneg hC0 (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  let C := Cdiv * C1 * ((n : ℝ) * C1) * Cf * L ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := min 1 (δf / (L + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hδf (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hLδ : L * δ ≤ δf := by
    have hh : δ * (L + 1) ≤ δf :=
      (le_div_iff₀ (show 0 < L + 1 by linarith)).mp (min_le_right _ _)
    nlinarith
  refine ⟨f, hf, hf0, δpower, C, δ, hpower, hC, hδ, hδ1, hagree, ?_⟩
  intro axis J q g a w b hJ hq hg ha hw hb
  obtain ⟨hTsmall, hRlip⟩ := hflux q g a hq hg ha
  have hZnorm (U : WholeHk n (k + 2)) :
      ‖transformedJetCLM axis J U‖ ≤ L * ‖U‖ :=
    (transformedJetCLM_norm_le axis J D hD hJ U).trans
      (mul_le_mul_of_nonneg_right hcap (norm_nonneg U))
  constructor
  · intro U hU
    exact hTsmall _ ((hZnorm U).trans
      ((mul_le_mul_of_nonneg_left hU hL0).trans hLδ))
  · intro ρ hρ hρδ U V hU hV
    let ZU := transformedJetCLM axis J U
    let ZV := transformedJetCLM axis J V
    let RU : Fin n → WholeHk n (k + 1) := fun i =>
      sobolevFluxRemainderComponent hk f hf hf0 ((p - 2) / 2) q g a ZU i
    let RV : Fin n → WholeHk n (k + 1) := fun i =>
      sobolevFluxRemainderComponent hk f hf hf0 ((p - 2) / 2) q g a ZV i
    have hρ' : L * ρ ≤ δf :=
      (mul_le_mul_of_nonneg_left hρδ hL0).trans hLδ
    have hZU : ‖ZU‖ ≤ L * ρ := (hZnorm U).trans (mul_le_mul_of_nonneg_left hU hL0)
    have hZV : ‖ZV‖ ≤ L * ρ := (hZnorm V).trans (mul_le_mul_of_nonneg_left hV hL0)
    have hZd : ‖ZU - ZV‖ ≤ L * ‖U - V‖ := by
      change ‖transformedJetCLM axis J U - transformedJetCLM axis J V‖ ≤ _
      rw [← map_sub]
      exact hZnorm _
    have hRd : ‖RU - RV‖ ≤ Cf * L ^ 2 * ρ * ‖U - V‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact ((hRlip (L * ρ) (mul_nonneg hL0 hρ) hρ' ZU ZV hZU hZV i).trans
        (mul_le_mul_of_nonneg_left hZd (mul_nonneg hCf (mul_nonneg hL0 hρ)))).trans_eq
          (by ring)
    have hweight :
        scalarFamilyMultiplierCLM w (matrixSobolevCLM J RU) -
          scalarFamilyMultiplierCLM w (matrixSobolevCLM J RV) =
        scalarFamilyMultiplierCLM w (matrixSobolevCLM J (RU - RV)) := by
      simp only [map_sub]
    calc
      ‖fullSobolevNonlinearity hk p axis f hf hf0 J q g a w b U -
        fullSobolevNonlinearity hk p axis f hf hf0 J q g a w b V‖ ≤
          Cdiv * ‖scalarFamilyMultiplierCLM w (matrixSobolevCLM J RU) -
            scalarFamilyMultiplierCLM w (matrixSobolevCLM J RV)‖ :=
        normalizedSobolevDivergenceCLM_norm_sub_le p axis b D hD hb _ _
      _ = Cdiv * ‖scalarFamilyMultiplierCLM w (matrixSobolevCLM J (RU - RV))‖ := by
        rw [hweight]
      _ ≤ Cdiv * (C1 * ‖matrixSobolevCLM J (RU - RV)‖) :=
        mul_le_mul_of_nonneg_left
          (norm_scalarFamilyMultiplierCLM_apply_le w D hD hw _) hCdiv
      _ ≤ Cdiv * (C1 * (((n : ℝ) * C1) * ‖RU - RV‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (norm_matrixSobolevCLM_apply_le J D hD hJ _) hC1) hCdiv
      _ ≤ Cdiv * (C1 * (((n : ℝ) * C1) * (Cf * L ^ 2 * ρ * ‖U - V‖))) := by
        gcongr
      _ = C * ρ * ‖U - V‖ := by dsimp [C]; ring


end

end WeightedCalderon.Nonlinear
