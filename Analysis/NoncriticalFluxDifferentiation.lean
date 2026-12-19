module

public import FluxDerivative
public import PDE.FDeriv.Calculus
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Bootstrap.WeakFlux

/-! Differentiating the actual weighted nonlinear flux equation on its
noncritical set. The pointwise chain rule is the actual Frechet derivative
already proved in FluxDerivative. The distributional differentiation reuses
PDEAtlas's C1 weak-flux theorem (Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258). No differentiated PDE or globally
elliptic regularized flux is assumed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped InnerProductSpace

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def weightedFluxCoordinates (p : ℝ) (γ : E n → ℝ) (g : E n → E n) (i : Fin n) (x : E n) : ℝ :=
  γ x * flux p 1 (g x) i

theorem weightedFluxCoordinates_eq_flux (p : ℝ) (γ : E n → ℝ) (g : E n → E n)
    (i : Fin n) (x : E n) :
    weightedFluxCoordinates p γ g i x = flux p (γ x) (g x) i := by
  simp only [weightedFluxCoordinates, flux, one_mul, PiLp.smul_apply, smul_eq_mul]
  ring

theorem fluxDerivative_weight (p γ : ℝ) (a b : E n) :
    fluxDerivative p γ a b = γ • fluxDerivative p 1 a b := by
  simp only [fluxDerivative_apply, linearizedAction, one_mul, smul_smul]

theorem partialDeriv_weightedFluxCoordinates
    (p : ℝ) (γ : E n → ℝ) (g : E n → E n) (i k : Fin n) (x : E n)
    (hγ : DifferentiableAt ℝ γ x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    (∂[k] (weightedFluxCoordinates p γ g i)) x =
      (∂[k] γ) x * flux p 1 (g x) i +
        fluxDerivative p (γ x) (g x) ((∂[k] g) x) i := by
  have hJ := (hasFDerivAt_flux p 1 (g x) hne).comp x hg.hasFDerivAt
  have hJi := (EuclideanSpace.proj i).hasFDerivAt.comp x hJ
  change HasFDerivAt (fun y => flux p 1 (g y) i) _ x at hJi
  have hd : (∂[k] (fun y => flux p 1 (g y) i)) x =
      fluxDerivative p 1 (g x) ((∂[k] g) x) i := by
    change fderiv ℝ (fun y => flux p 1 (g y) i) x (EuclideanSpace.single k (1 : ℝ)) = _
    rw [hJi.fderiv]
    rfl
  unfold weightedFluxCoordinates
  rw [partialDeriv_mul hγ hJi.differentiableAt, hd,
    fluxDerivative_weight p (γ x) (g x) ((∂[k] g) x)]
  simp only [PiLp.smul_apply, smul_eq_mul]

theorem weightedFluxCoordinates_contDiffOn_one
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (γ : E n → ℝ) (g : E n → E n)
    (hγ : ContDiffOn ℝ 1 γ Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hne : ∀ x ∈ Ω, g x ≠ 0) (i : Fin n) :
    ContDiffOn ℝ 1 (weightedFluxCoordinates p γ g i) Ω := by
  intro x hx
  have hJ : ContDiffAt ℝ 1 (fun y => flux p 1 (g y)) x :=
    (contDiffAt_flux p 1 (g x) (hne x hx)).comp x (hg.contDiffAt (hΩ.mem_nhds hx))
  exact ((hγ.contDiffAt (hΩ.mem_nhds hx)).mul
    ((EuclideanSpace.proj i).contDiff.contDiffAt.comp x hJ)).contDiffWithinAt

theorem hasZeroWeakDivergenceOn_differentiated_weightedFlux
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p : ℝ) (γ : E n → ℝ) (g : E n → E n)
    (hγ : ContDiffOn ℝ 1 γ Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hne : ∀ x ∈ Ω, g x ≠ 0)
    (heq : HasZeroWeakDivergenceOn Ω (fun i x => flux p (γ x) (g x) i)) (k : Fin n) :
    HasZeroWeakDivergenceOn Ω (fun i x =>
      (∂[k] γ) x * flux p 1 (g x) i +
        fluxDerivative p (γ x) (g x) ((∂[k] g) x) i) := by
  have hQ : HasZeroWeakDivergenceOn Ω (weightedFluxCoordinates p γ g) :=
    heq.congr hΩ (fun i x _ => (weightedFluxCoordinates_eq_flux p γ g i x).symm)
  have hd := hQ.partialDeriv hΩ (weightedFluxCoordinates_contDiffOn_one Ω hΩ p γ g hγ hg hne) k
  apply hd.congr hΩ
  intro i x hx
  exact partialDeriv_weightedFluxCoordinates p γ g i k x
    ((hγ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
    ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)) (hne x hx)

end WeightedCalderon.NonlinearRegularity

end
