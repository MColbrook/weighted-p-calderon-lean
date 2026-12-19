module

public import CellTransport

/-!
# First weight-dependent slow transport and periodic corrector

For `b = log γ`, the first coefficient forcing in the manuscript is
`∇b · J(q)`. Only the two wave-plane components of `J(q)` are nonzero.
This module computes the actual weighted forcing moments and the exact
constants in equation (4.8), and constructs its compact smooth coupled
amplitude, phase, and periodic cell correction. It does not identify this
cell equation with a Taylor coefficient of the nonlinear PDE residual;
that additional derivative calculation is developed separately.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

theorem profileFluxFirst_contDiff (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (profileFluxFirst p hp) := by
  have heq : profileFluxFirst p hp =
      (fun s => phaseRadius p hp s ^ (p - 2) * wave p hp s) :=
    funext (profileFluxFirst_eq p hp)
  rw [heq]
  exact (phaseRadius_rpow_contDiff p hp (p - 2)).mul (wave_contDiff p hp)

theorem profileFluxSecond_contDiff (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (profileFluxSecond p hp) := by
  have heq : profileFluxSecond p hp =
      (fun s => phaseRadius p hp s ^ (p - 2) * waveSlope p hp s) :=
    funext (profileFluxSecond_eq p hp)
  rw [heq]
  exact (phaseRadius_rpow_contDiff p hp (p - 2)).mul (waveSlope_contDiff p hp)

theorem profileFluxFirst_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (profileFluxFirst p hp) (profilePeriod p) := by
  intro s
  rw [profileFluxFirst_eq, profileFluxFirst_eq, phaseRadius_periodic p hp s, wave_periodic p hp s]

theorem profileFluxSecond_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (profileFluxSecond p hp) (profilePeriod p) := by
  intro s
  rw [profileFluxSecond_eq, profileFluxSecond_eq, phaseRadius_periodic p hp s, waveSlope_periodic p hp s]

variable {ι : Type} [Fintype ι]

def firstWeightForcing (p : ℝ) (hp : 1 < p) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  coordinateDerivative a b z.1 * profileFluxFirst p hp z.2 +
    coordinateDerivative c b z.1 * profileFluxSecond p hp z.2

theorem firstWeightForcing_contDiffOn (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (firstWeightForcing p hp a c b) (U ×ˢ (univ : Set ℝ)) := by
  have hD₁ : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => coordinateDerivative a b z.1)
      (U ×ˢ (univ : Set ℝ)) :=
    (coordinateDerivative_contDiffOn U hU b hb a).comp contDiffOn_fst (fun _ hz => hz.1)
  have hD₂ : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => coordinateDerivative c b z.1)
      (U ×ˢ (univ : Set ℝ)) :=
    (coordinateDerivative_contDiffOn U hU b hb c).comp contDiffOn_fst (fun _ hz => hz.1)
  have hJ₁ : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => profileFluxFirst p hp z.2) :=
    (profileFluxFirst_contDiff p hp).comp contDiff_snd
  have hJ₂ : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => profileFluxSecond p hp z.2) :=
    (profileFluxSecond_contDiff p hp).comp contDiff_snd
  convert! (hD₁.mul hJ₁.contDiffOn).add (hD₂.mul hJ₂.contDiffOn) using 1

theorem firstWeightForcing_periodic (p : ℝ) (hp : 1 < p) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    Function.Periodic (fun s => firstWeightForcing p hp a c b (x, s)) (profilePeriod p) := by
  intro s
  dsimp only [firstWeightForcing]
  rw [profileFluxFirst_periodic p hp s, profileFluxSecond_periodic p hp s]

theorem firstWeightForcing_moment_amplitude (p : ℝ) (hp : 1 < p) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cellMomentAmplitude p hp (fun s => firstWeightForcing p hp a c b (x, s)) =
      coordinateDerivative a b x * (Real.pi * (p + 2) / (4 * (p - 1))) := by
  change weightedMoment p hp (wave p hp)
    (fun s => coordinateDerivative a b x * profileFluxFirst p hp s +
      coordinateDerivative c b x * profileFluxSecond p hp s) = _
  rw [weightedMoment_add p hp (wave p hp)
      (fun s => coordinateDerivative a b x * profileFluxFirst p hp s)
      (fun s => coordinateDerivative c b x * profileFluxSecond p hp s)
      (wave_contDiff p hp).continuous
      (continuous_const.mul (profileFluxFirst_contDiff p hp).continuous)
      (continuous_const.mul (profileFluxSecond_contDiff p hp).continuous),
    weightedMoment_const_mul, weightedMoment_const_mul]
  change coordinateDerivative a b x * (∫ s in (0 : ℝ)..profilePeriod p,
      cellWeight p hp s * wave p hp s * profileFluxFirst p hp s) +
    coordinateDerivative c b x * (∫ s in (0 : ℝ)..profilePeriod p,
      cellWeight p hp s * wave p hp s * profileFluxSecond p hp s) = _
  rw [forcing_moment_first, forcing_moment_cross, mul_zero, add_zero]

theorem firstWeightForcing_moment_phase (p : ℝ) (hp : 1 < p) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cellMomentPhase p hp (fun s => firstWeightForcing p hp a c b (x, s)) =
      coordinateDerivative c b x * (Real.pi * (3 * p - 2) / (4 * (p - 1))) := by
  change weightedMoment p hp (waveSlope p hp)
    (fun s => coordinateDerivative a b x * profileFluxFirst p hp s +
      coordinateDerivative c b x * profileFluxSecond p hp s) = _
  rw [weightedMoment_add p hp (waveSlope p hp)
      (fun s => coordinateDerivative a b x * profileFluxFirst p hp s)
      (fun s => coordinateDerivative c b x * profileFluxSecond p hp s)
      (waveSlope_contDiff p hp).continuous
      (continuous_const.mul (profileFluxFirst_contDiff p hp).continuous)
      (continuous_const.mul (profileFluxSecond_contDiff p hp).continuous),
    weightedMoment_const_mul, weightedMoment_const_mul]
  change coordinateDerivative a b x * (∫ s in (0 : ℝ)..profilePeriod p,
      cellWeight p hp s * waveSlope p hp s * profileFluxFirst p hp s) +
    coordinateDerivative c b x * (∫ s in (0 : ℝ)..profilePeriod p,
      cellWeight p hp s * waveSlope p hp s * profileFluxSecond p hp s) = _
  rw [forcing_moment_cross_reverse, forcing_moment_second, mul_zero, zero_add]

/-- Exact constants of the manuscript's first slow CR equation (4.8). -/
theorem firstWeightForcing_CR_source (p : ℝ) (hp : 1 < p) (a c : ι)
    (b : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cellCRForcing p hp (firstWeightForcing p hp a c b) x =
      ((-(p + 2) / (4 * p * (p - 1)) * coordinateDerivative a b x : ℝ) : ℂ) +
      Complex.I * ((-(3 * p - 2) / (4 * p * (p - 1)) * coordinateDerivative c b x : ℝ) : ℂ) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hp0 : p ≠ 0 := by linarith
  have hpm : p - 1 ≠ 0 := by linarith
  have hs (r d : ℝ) : -(d * (Real.pi * r / (4 * (p - 1)))) / (Real.pi * p) =
      -r / (4 * p * (p - 1)) * d := by
    field_simp [hpi, hp0, hpm]
  unfold cellCRForcing
  rw [firstWeightForcing_moment_amplitude, firstWeightForcing_moment_phase, hs, hs]

/-- Actual compact smooth first transport correction, preserving arbitrary
smooth logarithmic weights and all real p>1, including p=2. -/
theorem exists_first_weight_cell_corrector (p : ℝ) (hp : 1 < p)
    (K U : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (a c : ι) (hac : a ≠ c) (b : EuclideanSpace ℝ ι → ℝ) (hb : ContDiffOn ℝ ∞ b U) :
    ∃ (ell theta : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
      (V : Set (EuclideanSpace ℝ ι)),
      ContDiff ℝ ∞ ell ∧ ContDiff ℝ ∞ theta ∧
      HasCompactSupport ell ∧ HasCompactSupport theta ∧ ContDiff ℝ ∞ v ∧
      HasCompactSlowSupport v ∧
      (∀ x, Function.Periodic (fun s => v (x, s)) (profilePeriod p)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsNormalizedCellFamily p hp V
        (fun z => -transportFamily p hp a c (firstWeightForcing p hp a c b) ell theta z) v :=
  exists_compact_global_cell_transport_triple p hp K U hK hU hKU a c hac _
    (firstWeightForcing_contDiffOn p hp U hU a c b hb)
    (fun x _ => firstWeightForcing_periodic p hp a c b x)

end

end WeightedCalderon.Profile
