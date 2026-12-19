module

public import ActualSobolevCoefficientBundle
public import UniformSobolevNonlinearity

/-!
# Uniform nonlinear estimates for the actual finite-ansatz coefficients

The coefficient tuples are constructed from the genuine inverse coordinates,
Jacobian, finite correctors, background norm powers and normalization.
The smooth scalar extension agrees with the literal real power on the proved
small ball. Constants and radii are independent of the small parameter.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
theorem exists_actual_uniform_fullNonlinearity (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < C.radius ∧ ε ≤ 1 ∧
      ∀ k : ℕ, ∀ hk : ((n + 2 : ℕ) : ℝ) < 2 * ((k + 1 : ℕ) : ℝ),
      ∃ f : ℝ → ℝ, ∃ hf : ContDiff ℝ ∞ f, ∃ hf0 : f 0 = 0,
        ∃ δpower L δ : ℝ, 0 < δpower ∧ 0 ≤ L ∧ 0 < δ ∧ δ ≤ 1 ∧
          (∀ W : WholeHk (n + 2) (k + 1), ‖W‖ ≤ δpower →
            baseRepresentative (scalarSobolevReaction hk f hf hf0 W) =ᵐ[volume]
              (fun x => (1 + baseRepresentative W x) ^ ((p - 2) / 2) - 1)) ∧
          ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ε → ∀ hs : |h| < C.radius,
            ∃ B : FluxCoefficientGraphs (n + 2) k,
              ActualCoefficientRows p hp ell theta C v M c χ h hh hs B ∧
              fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b 0 = 0 ∧
              (∀ U : WholeHk (n + 2) (k + 2), ‖U‖ ≤ δ →
                ‖sobolevSquareIncrement hk B.q B.g (transformedJetCLM 0 B.J U)‖ ≤ δpower) ∧
              ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ U V : WholeHk (n + 2) (k + 2),
                ‖U‖ ≤ ρ → ‖V‖ ≤ ρ →
                ‖fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b U -
                  fullSobolevNonlinearity hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b V‖ ≤
                    L * ρ * ‖U - V‖ := by
  obtain ⟨ε, hε, hεR, hε1, hgraphs⟩ :=
    exists_actual_uniform_coefficient_graphs p hp ell theta C v hv hvp M c χ hc hχ hχc
  refine ⟨ε, hε, hεR, hε1, fun k hk => ?_⟩
  obtain ⟨D, hD, hB⟩ := hgraphs k
  obtain ⟨f, hf, hf0, δpower, L, δ, hpower, hL, hδ, hδ1, hagree, hestimate⟩ :=
    exists_uniform_fullSobolevNonlinearity_estimate hk p D hD
  refine ⟨f, hf, hf0, δpower, L, δ, hpower, hL, hδ, hδ1, hagree, ?_⟩
  intro h hh hhε hs
  obtain ⟨B, hrows, hbounds⟩ := hB h hh hhε hs
  rcases hbounds with ⟨hJ, hq, hg, ha, hw, hb⟩
  obtain ⟨hT, hLip⟩ := hestimate 0 B.J B.q B.g B.a B.w B.b hJ hq hg ha hw hb
  exact ⟨B, hrows,
    fullSobolevNonlinearity_zero hk p 0 f hf hf0 B.J B.q B.g B.a B.w B.b,
    hT, hLip⟩


end

end WeightedCalderon.Nonlinear
