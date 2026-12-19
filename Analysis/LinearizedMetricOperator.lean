module

public import LinearizedConductivityMetric
public import ConductivityGreenIdentity
public import PDE.FDeriv.Operators

/-!
# Literal DJ divergence is the constructed metric Laplacian

Mathlib's actual Frechet gradient is used, not a supplied coordinate vector.
The pointwise flux identity holds as a total derivative expression; the
classical Laplace-Beltrami and harmonic conclusions additionally require
the displayed smoothness and noncriticality. The Green-law conclusion is
an identification from an actual distributional law, not existence of a
Green kernel. Author: Codex AI. Matrix tensor API
reused from Codex AI; gradient API from Mathlib and
the attributed PDEAtlas port; metric calculus from OpenAICalderon.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal
open scoped ContDiff Gradient

variable {n : ℕ} {Ω : Set (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem conductivityFlux_linearized (p : ℝ) (γ : Space n → ℝ)
    (a : Space n → Space n) (f : Space n → ℝ) (x : Space n) (i : Fin n) :
    conductivityFlux (linearizedConductivity p γ a) f x i =
      fluxDerivative p (γ x) (a x) (gradient f x) i := by
  rw [NonlinearRegularity.clm_apply_eq_matrix_sum]
  unfold conductivityFlux linearizedConductivity coefficient
  apply Finset.sum_congr rfl
  intro j hj
  rw [PDE.gradient_apply_eq_partialDeriv]
  rfl

theorem conductivityDivergence_linearized (p : ℝ) (γ : Space n → ℝ)
    (a : Space n → Space n) (f : Space n → ℝ) (x : Space n) :
    conductivityDivergence (linearizedConductivity p γ a) f x =
      ∑ i : Fin n, PDE.partialDeriv i
        (fun y ↦ fluxDerivative p (γ y) (a y) (gradient f y) i) x := by
  unfold conductivityDivergence
  simp_rw [conductivityFlux_linearized]
  rfl

theorem volume_mul_laplace_linearized (hn : 2 < n) (hΩ : IsOpen Ω)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (f : Space n → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) {x : Space n} (hx : x ∈ Ω) :
    CalderonN.chartVolume (linearizedMetric p γ a) x *
      CalderonN.laplace (linearizedMetric p γ a) f x =
        ∑ i : Fin n, PDE.partialDeriv i
          (fun y ↦ fluxDerivative p (γ y) (a y) (gradient f y) i) x := by
  exact (volume_mul_laplace_conductivity hn hΩ (linearizedConductivity p γ a)
    (fun i j ↦ coefficient_contDiffOn Ω hΩ p γ a hγ ha hne i j)
    (fun y hy ↦ linearizedConductivity_posDef p hp γ a y (hγpos y hy) (hne y hy)) f hf hx).trans
      (conductivityDivergence_linearized p γ a f x)

theorem harmonic_iff_linearizedDivergence_zero (hn : 2 < n) (hΩ : IsOpen Ω)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (f : Space n → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) :
    CalderonN.Harmonic Ω (linearizedMetric p γ a) f ↔
      ∀ x ∈ Ω, (∑ i : Fin n, PDE.partialDeriv i
        (fun y ↦ fluxDerivative p (γ y) (a y) (gradient f y) i) x) = 0 := by
  exact (harmonic_iff_conductivityDivergence_zero hn hΩ (linearizedConductivity p γ a)
    (fun i j ↦ coefficient_contDiffOn Ω hΩ p γ a hγ ha hne i j)
    (fun y hy ↦ linearizedConductivity_posDef p hp γ a y (hγpos y hy) (hne y hy)) f hf).trans
      (by simp_rw [conductivityDivergence_linearized])

set_option maxHeartbeats 1500000 in
theorem greenGerm_of_linearized_tensor_integral_identity (hn : 2 < n) (hΩ : IsOpen Ω)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hne : ∀ x ∈ Ω, a x ≠ 0)
    (G : Space n × Space n → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (hSym : ∀ q ∈ CalderonN.OffDiagonal Ω, G q = G (q.2,q.1))
    (hLoc : ∀ y ∈ Ω, LocallyIntegrableOn (fun x ↦ G (x,y)) Ω)
    (hWeak : ∀ y ∈ Ω, ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x in Ω, G (x,y) *
        (-(∑ i : Fin n, PDE.partialDeriv i
          (fun z ↦ fluxDerivative p (γ z) (a z) (gradient φ z) i) x))) = φ y) :
    CalderonN.GreenGerm Ω (linearizedMetric p γ a) G := by
  apply greenGerm_of_conductivity_integral_identity hn hΩ (linearizedConductivity p γ a)
    (fun i j ↦ coefficient_contDiffOn Ω hΩ p γ a hγ ha hne i j)
    (fun y hy ↦ linearizedConductivity_posDef p hp γ a y (hγpos y hy) (hne y hy)) G hG hSym hLoc
  simpa only [conductivityDivergence_linearized] using hWeak

end WeightedCalderon.ConductivityMetric
