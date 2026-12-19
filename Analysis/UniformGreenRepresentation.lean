module

public import UniformResidualVanishing
public import ShrinkingDJTests

/-! Full compact smooth source representation and both literal point-source
laws for the genuine unshifted uniformly noncritical DJ inverse kernel.
The actual shrinking quadratic operator tests have positive trace at the
pole; actual inverse action and local L1 dominated convergence eliminate
the point residual. No shrinking family, inverse-action, point-source or
regularity certificate is an input to these raw-data theorems. All positive
dimensions, in particular dimension two, and every real p>1 are retained.
Reuses the attributed shrinking-test proof by Codex AI
and OpenAI Calderon/Mathlib/PDEAtlas proofs through the recorded imports.
New assembly: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "Kern" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "point" => uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "column" => uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "forcing" => uniformTestForcing (Ω : Set (Space (m+1))) Ω.isOpen p γ a hγ ha
  (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx)))

 theorem uniformGreenColumn_represents_smoothTest (q : Space (m+1)) (hq : q ∈ Ω)
    (ψ : SmoothTest Ω) : column q hq ψ = point q hq ψ := by
  obtain ⟨φ,κ,B,K,hκeq,hκ,hB,hK,hKΩ,hφ,hzero⟩ :=
    exists_shrinking_uniform_DJ_tests (n := m+1) (Ω : Set (Space (m+1))) Ω.isOpen p hp γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) q hq
      (lt_of_lt_of_le hc (hlo q hq))
  exact uniformGreenColumn_eq_point_of_operator_tests (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq K hK hKΩ φ (fun k => (hφ k).1) κ hκ.ne'
    (fun k => (hφ k).2.1) (fun k => (hφ k).2.2.1) B (fun k => (hφ k).2.2.2) hzero ψ

 theorem uniformGreenKernel_smooth_source_representation (q : Space (m+1)) (hq : q ∈ Ω)
    (ψ : SmoothTest Ω) :
    Integrable (fun y => Kern (q,y) * ψ y) (domainMeasure Ω) ∧
      (∫ y, Kern (q,y) * ψ y ∂domainMeasure Ω) = point q hq ψ := by
  exact ⟨uniformGreenKernel_integrable_mul_smoothTest (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq ψ,
    uniformGreenColumn_represents_smoothTest (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi q hq ψ⟩

 theorem uniformGreenKernel_point_source_rows (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : TestFunctionOn (m+1) (Ω : Set (Space (m+1)))) :
    Integrable (fun y => Kern (q,y) *
      (-∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y)) (domainMeasure Ω) ∧
      (∫ y, Kern (q,y) *
        (-∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y) ∂domainMeasure Ω) = φ.1.toFun q := by
  have h := uniformGreenKernel_smooth_source_representation (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq (forcing φ)
  rw [uniformSourcePointValue_test_inverse (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq φ] at h
  have he (y : Space (m+1)) : forcing φ y =
      -∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) y := by
    simpa only [uniformTestFlux] using uniformTestForcing_apply (Ω : Set (Space (m+1))) Ω.isOpen p γ a hγ ha
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx))) φ y
  simpa only [he] using h

 theorem uniformGreenKernel_point_source_columns (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : TestFunctionOn (m+1) (Ω : Set (Space (m+1)))) :
    Integrable (fun x => Kern (x,q) *
      (-∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x)) (domainMeasure Ω) ∧
      (∫ x, Kern (x,q) *
        (-∑ i : Fin (m+1), PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) ∂domainMeasure Ω) = φ.1.toFun q := by
  have h := uniformGreenKernel_point_source_rows (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq φ
  have he (x : Space (m+1)) : Kern (x,q) = Kern (q,x) :=
    uniformGreenKernel_symmetric (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi x q
  simpa only [he] using h

end WeightedCalderon.GreenSource
end
