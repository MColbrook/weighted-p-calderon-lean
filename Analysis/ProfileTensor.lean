module

public import ProfileCell
public import FluxDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual Frechet derivative on the canonical Euclidean profile

This closes the tensor identification in source `eq:nc-2.9` and
`eq:nc-2.10`: the explicit cell coefficients are the entries of the actual
nonlinear-flux derivative on the canonical Euclidean two-plane. The
profile is nonzero for every real `p>1`; no derivative equation is assumed.
Author: Codex AI. This newly authored module is
not part of that agent's independent review of the earlier profile files.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace

noncomputable section

/-- The actual profile vector in the canonical Euclidean two-plane. -/
def euclideanProfile (p : ℝ) (hp : 1 < p) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![wave p hp s, waveSlope p hp s]

@[simp] theorem euclideanProfile_zero (p : ℝ) (hp : 1 < p) (s : ℝ) :
    euclideanProfile p hp s 0 = wave p hp s := rfl

@[simp] theorem euclideanProfile_one (p : ℝ) (hp : 1 < p) (s : ℝ) :
    euclideanProfile p hp s 1 = waveSlope p hp s := rfl

theorem euclideanProfile_norm_sq (p : ℝ) (hp : 1 < p) (s : ℝ) :
    ‖euclideanProfile p hp s‖ ^ 2 = phaseRadius p hp s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [Fin.sum_univ_two, euclideanProfile_zero, euclideanProfile_one, deriv_wave] using
    wave_sum_sq p hp s

theorem euclideanProfile_norm (p : ℝ) (hp : 1 < p) (s : ℝ) :
    ‖euclideanProfile p hp s‖ = phaseRadius p hp s :=
  (sq_eq_sq₀ (norm_nonneg _) (phaseRadius_pos p hp s).le).mp (euclideanProfile_norm_sq p hp s)

theorem euclideanProfile_ne_zero (p : ℝ) (hp : 1 < p) (s : ℝ) :
    euclideanProfile p hp s ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [euclideanProfile_norm]
  exact ne_of_gt (phaseRadius_pos p hp s)

theorem euclideanProfile_inner (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪euclideanProfile p hp s, v⟫_ℝ = wave p hp s * v 0 + waveSlope p hp s * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem fluxDerivative_profile_first (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (fluxDerivative p 1 (euclideanProfile p hp s) v) 0 =
      cellB11 p hp s * v 0 + cellB12 p hp s * v 1 := by
  have hr0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using
      phaseRadius_rpow_add_two p hp s (p - 4)
  have hR : phaseRadius p hp s ^ 2 = wave p hp s ^ 2 + waveSlope p hp s ^ 2 := by
    simpa only [deriv_wave] using (wave_sum_sq p hp s).symm
  rw [fluxDerivative_apply]
  simp only [linearizedAction, euclideanProfile_norm, euclideanProfile_inner,
    one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanProfile_zero]
  rw [hpow]
  simp only [cellB11, cellB12]
  field_simp [hr0]
  rw [hR]
  ring

theorem fluxDerivative_profile_second (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (fluxDerivative p 1 (euclideanProfile p hp s) v) 1 =
      cellB12 p hp s * v 0 + cellB22 p hp s * v 1 := by
  have hr0 := ne_of_gt (phaseRadius_pos p hp s)
  have hpow : phaseRadius p hp s ^ (p - 2) =
      phaseRadius p hp s ^ (p - 4) * phaseRadius p hp s ^ 2 := by
    simpa only [show p - 4 + 2 = p - 2 by ring] using
      phaseRadius_rpow_add_two p hp s (p - 4)
  have hR : phaseRadius p hp s ^ 2 = wave p hp s ^ 2 + waveSlope p hp s ^ 2 := by
    simpa only [deriv_wave] using (wave_sum_sq p hp s).symm
  rw [fluxDerivative_apply]
  simp only [linearizedAction, euclideanProfile_norm, euclideanProfile_inner,
    one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanProfile_one]
  rw [hpow]
  simp only [cellB12, cellB22, waveD]
  field_simp [hr0]
  rw [hR]
  ring

/-- The complete matrix action of the genuine derivative, for every vector. -/
theorem fluxDerivative_profile_action (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fluxDerivative p 1 (euclideanProfile p hp s) v =
      WithLp.toLp 2 ![cellB11 p hp s * v 0 + cellB12 p hp s * v 1,
        cellB12 p hp s * v 0 + cellB22 p hp s * v 1] := by
  ext i
  fin_cases i
  · exact fluxDerivative_profile_first p hp s v
  · exact fluxDerivative_profile_second p hp s v

/-- Actual Frechet differentiability at the profile, with the displayed cell
matrix action identified above. -/
theorem hasFDerivAt_flux_profile (p : ℝ) (hp : 1 < p) (s : ℝ) :
    HasFDerivAt (flux p 1) (fluxDerivative p 1 (euclideanProfile p hp s))
      (euclideanProfile p hp s) :=
  hasFDerivAt_flux p 1 _ (euclideanProfile_ne_zero p hp s)

theorem fderiv_flux_profile_action (p : ℝ) (hp : 1 < p) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (flux p 1) (euclideanProfile p hp s) v =
      WithLp.toLp 2 ![cellB11 p hp s * v 0 + cellB12 p hp s * v 1,
        cellB12 p hp s * v 0 + cellB22 p hp s * v 1] := by
  rw [(hasFDerivAt_flux_profile p hp s).fderiv]
  exact fluxDerivative_profile_action p hp s v

/-- The actual derivative has the scalar transverse action on every vector
orthogonal to the profile. This supplies the transverse block after any
orthogonal embedding of the canonical two-plane into the ambient space. -/
theorem fluxDerivative_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p γ : ℝ) (a v : E) (hv : ⟪a, v⟫_ℝ = 0) :
    fluxDerivative p γ a v = (γ * ‖a‖ ^ (p - 2)) • v := by
  rw [fluxDerivative_apply]
  simp [linearizedAction, hv]

end

end WeightedCalderon.Profile
