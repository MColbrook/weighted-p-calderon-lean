module

public import BallMeanEnergy
public import PDE.FDeriv.Operators
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! The actual ball Poincare energy estimate for genuine smooth compact
functions and their literal classical gradients. The Sobolev graph and
its base/gradient identifications are constructed, rather than supplied as
an analytic certificate. New bridge: Codex AI; actual smooth
graphs and Poincare are attributed PDEAtlas proofs, Apache-2.0. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.AnchoredBall

open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Sobolev Gradient
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ}

 theorem smoothGraph_gradient_ae (Ω : Set ℝ^n) (u : ℝ^n → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) :
    (wkpGradientCLM (mkWkpSpaceOnOfContDiff (k := 1) (p := 2) (Ω := Ω) u hu hc) : ℝ^n → ℝ^n)
      =ᵐ[SobolevSpace.domainMeasure n Ω] gradient u := by
  let U := mkWkpSpaceOnOfContDiff (k := 1) (p := 2) (Ω := Ω) u hu hc
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, ∀ i : Fin n,
      (wkpCoordinateCLM (singleDerivIndex n i) U : ℝ^n → ℝ) x = PDE.partialDeriv i u x := by
    apply ae_all_iff.mpr
    intro i
    simpa only [wkpCoordinateCLM_apply, U, singleDerivIndex_toList, PDE.iteratedPartialDeriv] using!
      mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal)) (Ω := Ω) u hu hc (singleDerivIndex n i)
  filter_upwards [wkpGradientCLM_apply_ae U, hrows] with x hx hrow
  ext i
  exact (hx i).trans ((hrow i).trans (PDE.gradient_apply_eq_partialDeriv u x i).symm)

 theorem exists_smooth_ball_mean_energy_bound [Fact (0 < n)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ^n) (r : ℝ), 0 < r →
      ∀ (u : ℝ^n → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        (∫ y in ball x r, (u y - ⨍ z, u z ∂SobolevSpace.domainMeasure n (ball x r)) ^ 2) ≤
          (C * r) ^ 2 * ∫ y in ball x r, ‖gradient u y‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_ball_mean_energy_bound (n := n)
  refine ⟨C, hC, fun x r hr u hu hc => ?_⟩
  let U := mkWkpSpaceOnOfContDiff (k := 1) (p := (2 : ENNReal)) (Ω := ball x r) u hu hc
  let μ := SobolevSpace.domainMeasure n (ball x r)
  have hb : (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[μ] u := by
    simpa only [wkpBaseCoordinateCLM_apply, U, baseIndex_toList, PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal)) (Ω := ball x r) u hu hc (baseIndex n 1)
  have havg : (⨍ y, wkpBaseCoordinateCLM U y ∂μ) = ⨍ y, u y ∂μ := average_congr hb
  have hcenter : (fun y => (wkpBaseCoordinateCLM U y - ⨍ z, wkpBaseCoordinateCLM U z ∂μ) ^ 2)
      =ᵐ[μ] (fun y => (u y - ⨍ z, u z ∂μ) ^ 2) := by
    filter_upwards [hb] with y hy
    rw [hy, havg]
  have hgrad : ‖wkpGradientCLM U‖ ^ 2 = ∫ y, ‖gradient u y‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothGraph_gradient_ae (ball x r) u hu hc] with y hy
    rw [hy, real_inner_self_eq_norm_sq]
  have hp := hP x r hr U
  change (∫ y, (u y - ⨍ z, u z ∂μ) ^ 2 ∂μ) ≤ _
  calc
    _ = ∫ y, (wkpBaseCoordinateCLM U y - ⨍ z, wkpBaseCoordinateCLM U z ∂μ) ^ 2 ∂μ :=
      (integral_congr_ae hcenter).symm
    _ ≤ (C * r) ^ 2 * ‖wkpGradientCLM U‖ ^ 2 := hp
    _ = _ := by rw [hgrad]

end WeightedCalderon.AnchoredBall

end
