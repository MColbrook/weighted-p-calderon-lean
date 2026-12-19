module

public import UniformPointSources
public import UniformSourceTestInverse

/-! The constructed point functional, not a desired Green law, sends
an actual compact test's genuine negative-divergence forcing to the
test's value. This reuses the actual compact-test IBP, H10 density and
unshifted inverse-action proof by Codex AI.
New representative/point-functional bridge: Codex AI.
No point-source or inverse-action premise is added. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem compactTestSource_uniformTestForcing_eq {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (hΩb : Bornology.IsBounded (Ω : Set (Space n)))
    (p δ : ℝ) (hδ : 0 < δ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space n)))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space n)))
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (φ : TestFunctionOn n (Ω : Set (Space n))) :
    compactTestSource Ω hΩb (uniformTestForcing (Ω : Set (Space n)) Ω.isOpen p γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ) =
      uniformDJForcingLp (Ω : Set (Space n)) Ω.isOpen p δ hδ γ a hγ ha halo φ := by
  apply Lp.ext
  exact (compactTestSource_ae Ω hΩb _).trans
    (uniformTestForcingLp_ae (Ω : Set (Space n)) Ω.isOpen p γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ).symm

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

 theorem uniformSourcePointValue_test_inverse (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : TestFunctionOn (m+1) (Ω : Set (Space (m+1)))) :
    uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq
      (uniformTestForcing (Ω : Set (Space (m+1))) Ω.isOpen p γ a hγ ha
        (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ) = φ.1.toFun q := by
  let f := uniformTestForcing (Ω : Set (Space (m+1))) Ω.isOpen p γ a hγ ha
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ
  let v := uniformSmoothSourceReading (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi f
  have hrep := uniformSmoothSourceReading_ae (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi f
  have heq := compactTestSource_uniformTestForcing_eq Ω hΩb p δ hδ γ a hγ ha halo φ
  change compactTestSource Ω hΩb f = _ at heq
  rw [heq] at hrep
  exact uniformDJSource_test_reading_eq (n := m+1) (Ω : Set (Space (m+1))) (Nat.succ_pos m)
    Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ v
    (uniformSmoothSourceReading_smooth (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi f).continuousOn
    hrep hq

end WeightedCalderon.GreenSource
end
