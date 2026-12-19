module

public import CappedGlobalDivergenceSystem

/-! Actual rational capped Jacobian coefficient classes at any genuine
measurable field. The pinned PDEAtlas measurable Hessian constructor
constructs the L-infinity classes, representatives, entry bounds and
ellipticity. The actual density gradient is proved equal to the capped
flux, and its actual tensor symmetry supplies AE symmetry. In particular
there is no regularity or Lipschitz premise on the input field and no
coefficient certificate is taken as input. Constants retain their genuine
fixed-epsilon/L dependence; no regularization-uniform bound is inferred.
Reuse: pinned Apache-2.0 PDEAtlas measurable linearized coefficients and
our already checked CappedGlobalDivergenceSystem constructor. Factoring
the actual construction for both main/reference fields: Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_jacobian_coefficients_of_measurable
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n Ω)) :
    ∃ B : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x =>
          jacobianMatrix (cappedRegularizedFlux p 1 ε L) (a x) i j) ∧
      (∀ i j,‖B i j‖ ≤ (cappedUpperConstant p 1 ε L).toNNReal) ∧
      AEUniformlyElliptic B (cappedLowerConstant p 1 ε L) ∧
      (∀ᵐ x ∂domainMeasure n Ω,∀ i j,B i j x=B j i x) := by
  have hD : ContDiff ℝ 2 (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (cappedEnergyDensity_contDiff p 1 ε L hε hL).of_le (by simp)
  have hθ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  obtain ⟨B,hBrep,hBbound,hB⟩ :=
    exists_measurable_linearizedCoefficients_of_gradientDensity
      hD (cappedEnergyDensity_hessian_norm_le p 1 ε L hp (by norm_num) hε hL) hθ
      (fun z ξ => (cappedEnergyHessian_global_bounds p 1 ε L hp (by norm_num) hε hL z ξ).1) ha
  have hDJ : gradient (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ)=
      cappedRegularizedFlux p 1 ε L :=
    funext (gradient_cappedEnergyDensity p 1 ε L hε hL)
  simp only [hDJ] at hBrep
  refine ⟨B,hBrep,hBbound,hB,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hBrep i))] with x hx
  intro i j
  rw [hx i j,hx j i]
  exact capped_jacobian_symmetric p ε L hε hL (a x) i j

end WeightedCalderon.CriticalRegularity
