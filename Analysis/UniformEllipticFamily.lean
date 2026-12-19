module

public import ActualEllipticCoefficientBundle
public import NativeAdjointIntegral

/-!
# Genuine uniformly controlled coefficient families

Every field is a literal property of actual smooth coefficient functions,
actual W1-infinity graphs, true derivative-word L-infinity classes or
ellipticity. There is no solver, solution, regularity estimate, inverse
bound or desired theorem field. The source constructor below discharges
all these properties from the proved actual finite wave coefficient bundle.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
Actual source coefficient construction: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev ContDiff
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile WeightedCalderon.WeakProblem WeightedCalderon.CompactTest

abbrev SmallParameter (radius : ℝ) := {h : ℝ // 0 < h ∧ h ≤ radius}

structure UniformEllipticFamily (n : ℕ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  floor : ℝ
  floor_pos : 0 < floor
  budget : ℝ
  budget_nonneg : 0 ≤ budget
  cap : ℕ → ℝ
  cap_nonneg : ∀ r, 0 ≤ cap r
  coefficient : SmallParameter radius → FullLinearCoefficientIndex n → Space n → ℝ
  smooth : ∀ s t, ContDiff ℝ (⊤ : ℕ∞) (coefficient s t)
  graph : SmallParameter radius → FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n)
  graph_rows : ∀ s t, ∀ d : DerivIndex n 1,
    ((graph s t : WkpAmbientOn n 1 ∞ univ) d : Space n → ℝ) =ᵐ[volume]
      PDE.iteratedPartialDeriv d.toList (coefficient s t)
  jets : SmallParameter radius → FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ
  jets_rows : ∀ s t β, (jets s t β : Space n → ℝ) =ᵐ[domainMeasure n univ]
    PDE.iteratedPartialDeriv β (coefficient s t)
  lipschitz : SmallParameter radius → FullLinearCoefficientIndex n → NNReal
  lipschitz_spec : ∀ s t, LipschitzWith (lipschitz s t) (coefficient s t)
  lipschitz_bound : ∀ s t, (lipschitz s t : ℝ) ≤ (n : ℝ) * budget / (s : ℝ)
  base_bound : ∀ s t, ‖wkpBaseCoordinateCLM (graph s t)‖ ≤ budget
  graph_bound : ∀ s t, ‖graph s t‖ ≤ budget / (s : ℝ)
  elliptic : ∀ s, AEUniformlyElliptic
    (fun i j ↦ wkpBaseCoordinateCLM (graph s (.inr (.inr (i,j))))) floor
  scaled_jets : ∀ (s : SmallParameter radius) r t β, β.length ≤ r → (s : ℝ) ^ β.length * ‖jets s t β‖ ≤ cap r

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_actual_uniformEllipticFamily (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c χ : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) (hχone : ∀ x ∈ Ω, χ x = 1) :
    ∃ (E : Fin (n + 2) → Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (G : Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
      (W : UniformEllipticFamily (n + 2)),
      W.radius < C.radius ∧ W.floor = modelEllipticityLower p / 2 ∧
      (∀ s t, W.coefficient s t = extendedFullLinearCoefficient 0 1 p E G χ (s : ℝ) t) ∧
      ∀ (s : SmallParameter W.radius), ∀ hs : |(s : ℝ)| < C.radius, ∀ φ : SmoothTest Ω, ∀ y ∈ Ω,
        actualTransformedLinearizedScalar p hp ell theta C v M c (s : ℝ) s.property.1.ne' hs φ y =
          extendedFullLinearTestOperator 0 1 p (s : ℝ) E G hE hG χ hχ φ y := by
  obtain ⟨E, G, hE, hG, ε, B, D, he, heR, he1, hB, hD, hactual⟩ :=
    exists_actual_uniform_elliptic_coefficients p hp ell theta C v hv hvp M c χ hc hχ hχc hχnonneg hχone
  choose A Lip J hRows hLip hLipBound hBase hNorm hEll hDrift hPotential hJ hJcap hSource using
    fun s : SmallParameter ε ↦ hactual (s : ℝ) s.property.1 s.property.2
  let W : UniformEllipticFamily (n + 2) :=
    { radius := ε
      radius_pos := he
      radius_le_one := he1
      floor := modelEllipticityLower p / 2
      floor_pos := div_pos (modelEllipticityLower_pos p hp) (by norm_num)
      budget := B
      budget_nonneg := hB
      cap := D
      cap_nonneg := hD
      coefficient := fun s ↦ extendedFullLinearCoefficient 0 1 p E G χ (s : ℝ)
      smooth := fun s t ↦ (extendedFullLinearCoefficient_contDiff 0 1 p E G hE hG χ hχ (s : ℝ) t).of_le
        (by exact_mod_cast le_top)
      graph := A
      graph_rows := hRows
      jets := J
      jets_rows := hJ
      lipschitz := Lip
      lipschitz_spec := hLip
      lipschitz_bound := hLipBound
      base_bound := hBase
      graph_bound := hNorm
      elliptic := hEll
      scaled_jets := fun s r t β hβ ↦ hJcap s r t β hβ }
  exact ⟨E, G, hE, hG, W, heR, rfl, fun _ _ ↦ rfl, fun s hs φ y hy ↦ hSource s hs φ y hy⟩

end WeightedCalderon.Friedrichs
