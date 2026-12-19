module

public import JacobianDeterminant
public import TransformedFlux
public import Proof.CalderonN.MetricCalculus

/-!
# Genuine smooth normalized tensor family on the proved h strip

The spatial Jacobian and normalized gradient are the actual constructed
families. The flux regularization is used only to make a global smooth
Taylor family; its genuine derivative agrees with the actual p tensor
outside the proved radius. No coefficient smoothness is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped InnerProductSpace ContDiff

noncomputable section

noncomputable def endomorphismAdjointRealCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) where
  toFun A := A.adjoint
  map_add' A B := map_add ContinuousLinearMap.adjoint A B
  map_smul' c A := by simpa using map_smulₛₗ ContinuousLinearMap.adjoint c A
  cont := ContinuousLinearMap.adjoint.continuous

theorem contDiff_endomorphism_det {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (n : ℕ) (A : D → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun z => (A z).det) := by
  have hentry (i j : Fin (n + 2)) : ContDiff ℝ ∞ (fun z => CalderonN.coordinateMatrix (A z) i j) := by
    have hrow : ContDiff ℝ ∞ (fun z => A z (CalderonN.axis j)) := hA.clm_apply contDiff_const
    convert! (waveCoordinate i).contDiff.comp hrow using 1
    funext z
    simp [CalderonN.coordinateMatrix_apply]
  have hdet : ContDiff ℝ ∞ (fun z => (CalderonN.coordinateMatrix (A z)).det) :=
    contDiffOn_univ.mp (CalderonN.contDiffOn_det_of_entries
      (g := fun z => CalderonN.coordinateMatrix (A z)) (fun i j => (hentry i j).contDiffOn))
  convert! hdet using 1
  funext z
  exact (CalderonN.coordinateMatrix_det_eq (A z)).symm

def rawNormalizedTensorFamily (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (Jreg : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  let A := correctedJacobianFamily n p hp ell theta z
  let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) z
  (phaseRadius p hp z.1.2 ^ (2 - p) / (kappa p * A.det)) •
    A.comp ((fderiv ℝ Jreg Q).comp A.adjoint)

def leadingNormalizedTensor (n : ℕ) (p : ℝ) (hp : 1 < p) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  let A := waveTriangularCLM n (deriv (flattenShift p hp) s) (deriv (flattenPhase p hp) s)
  (phaseRadius p hp s ^ (2 - p) / (kappa p * deriv (flattenPhase p hp) s)) •
    A.comp ((fluxDerivative p 1 (euclideanWaveVector p hp 0 1 s)).comp A.adjoint)

theorem rawNormalizedTensorFamily_contDiffOn (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (Jreg : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (hJreg : ContDiff ℝ ∞ Jreg) :
    ContDiffOn ℝ ∞ (rawNormalizedTensorFamily n p hp ell theta v M Jreg) {z | |z.2| < C.radius} := by
  let A := correctedJacobianFamily n p hp ell theta
  let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
  have hA : ContDiff ℝ ∞ A := correctedJacobianFamily_contDiff n p hp ell theta C.ell_smooth C.theta_smooth
  have hQ : ContDiff ℝ ∞ Q := normalizedGradientFamily_contDiff 0 1 ell theta _
    C.ell_smooth C.theta_smooth (finiteProfileFamily_contDiff p hp v hv M)
  have hAdj : ContDiff ℝ ∞ (fun z => (A z).adjoint) := by
    convert! (endomorphismAdjointRealCLM n).contDiff.comp hA using 1
  have hDJ : ContDiff ℝ ∞ (fderiv ℝ Jreg) := hJreg.fderiv_right (by simp)
  have hcongruence : ContDiff ℝ ∞ (fun z => (A z).comp ((fderiv ℝ Jreg (Q z)).comp (A z).adjoint)) :=
    hA.clm_comp ((hDJ.comp hQ).clm_comp hAdj)
  have hdet : ContDiff ℝ ∞ (fun z => (A z).det) := contDiff_endomorphism_det n A hA
  have hRpow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      phaseRadius p hp z.1.2 ^ (2 - p)) :=
    ((phaseRadius_contDiff p hp).comp contDiff_fst.snd).rpow_const_of_ne (fun z => (phaseRadius_pos p hp _).ne')
  intro z hz
  have hden : kappa p * (A z).det ≠ 0 := mul_ne_zero (kappa_pos p hp).ne'
    (correctedJacobianFamily_det_pos n p hp ell theta C z.2 hz z.1.1 z.1.2).ne'
  have hscalar : ContDiffAt ℝ ∞ (fun z => phaseRadius p hp z.1.2 ^ (2 - p) /
      (kappa p * (A z).det)) z := hRpow.contDiffAt.div (contDiffAt_const.mul hdet.contDiffAt) hden
  convert! (hscalar.smul hcongruence.contDiffAt).contDiffWithinAt using 1

theorem rawNormalizedTensorFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (Jreg : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))) :
    IsFastPeriodicFamily (profilePeriod p) (rawNormalizedTensorFamily n p hp ell theta v M Jreg) := by
  intro h x s
  have hA : correctedJacobianFamily n p hp ell theta ((x, s + profilePeriod p), h) =
      correctedJacobianFamily n p hp ell theta ((x, s), h) := by
    convert! correctedJacobianFamily_periodic n p hp ell theta h x s using 1
  have hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s + profilePeriod p), h) =
      normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h) := by
    convert! normalizedGradientFamily_periodic 0 1 (profilePeriod p) ell theta _
      (finiteProfileFamily_periodic p hp v hvp M) h x s using 1
  change rawNormalizedTensorFamily n p hp ell theta v M Jreg ((x, s + profilePeriod p), h) = _
  simp only [rawNormalizedTensorFamily]
  rw [hA, hQ, phaseRadius_periodic p hp s]

theorem rawNormalizedTensorFamily_zero (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (Jreg : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (hprofile : ∀ s, fderiv ℝ Jreg (euclideanWaveVector p hp 0 1 s) =
      fluxDerivative p 1 (euclideanWaveVector p hp 0 1 s))
    (x : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
    rawNormalizedTensorFamily n p hp ell theta v M Jreg ((x, s), 0) = leadingNormalizedTensor n p hp s := by
  have hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), 0) =
      euclideanWaveVector p hp 0 1 s := by
    exact normalizedGradientFamily_zero_of_leading p hp 0 1 ell theta _
      (finiteProfileFamily_at_zero p hp v M) x s
  simp only [rawNormalizedTensorFamily]
  rw [correctedJacobianFamily_zero, hQ, hprofile, waveTriangularCLM_det]
  rfl

theorem regularization_fderiv_agrees_exterior {n : ℕ} (p c : ℝ) (hc : 0 < c)
    (Jreg : EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)))
    (hagree : ∀ q, c ≤ ‖q‖ → Jreg q = flux p 1 q)
    (q : EuclideanSpace ℝ (Fin (n + 2))) (hq : c < ‖q‖) :
    fderiv ℝ Jreg q = fluxDerivative p 1 q := by
  have hne : q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hc hq))
  have heq : Jreg =ᶠ[nhds q] flux p 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hq] with z hz
    exact hagree z hz.le
  rw [heq.fderiv_eq, fderiv_flux p 1 q hne]

end

end WeightedCalderon.Profile
