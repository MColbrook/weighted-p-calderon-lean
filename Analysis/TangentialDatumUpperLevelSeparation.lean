module

public import NativeUpperCutoffBands
public import TangentialDatumUpperTail
public import ScaledHalfspaceH10LevelSeparation

/-! Actual tangential datum yields radius-uniform source-component separation.
The genuine local face datum constructs a real H10 cutoff upper tail.
On the true cutoff-one ball all shifted level measures and band weak-row
energies are identified, and the actual exterior-anchored Poincare
separation is transported to the original component. No initial high-set
smallness, H10/test certificate, extended PDE or unknown gradient
continuity is assumed. The result is a function/weak-graph separation
step; the actual source upper-energy iteration is separate.
Codex AI; reuse attributed native trace, cutoff,
zero-extension and full-ball Poincare proofs in the imports. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_tangential_datum_upper_level_separation {m : ℕ} :
    ∃ C : ℝ,0 < C ∧
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ∀ f : EuclideanSpace ℝ (Fin (m+1)) → ℝ,ContDiff ℝ ∞ f →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ l : Fin (m+1),l ≠ PDE.Common.lastIndex (n := m+1) →
      ∀ (η θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (k0 : ℝ),0 ≤ k0 →
      (∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
        θ.toFun (joinTangentialNormal (y,0))=1) →
      (∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ k0) →
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      (∀ x ∈ ball P R,η.toFun x=1) →
      ∀ a b : ℝ,k0 ≤ a → a < b →
      let N := partialDerivCLM l (W+H);
      (b-a)^2*((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM N x}))^2 ≤
        C*R^2*(∑ i : Fin (m+1),∫ x in ball P R ∩
            {x | a < wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < b},
              (wkpCoordinateCLM (singleDerivIndex (m+1) i) N x)^2
                ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))*
          (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (ball P R ∩
            {x | a < wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < b}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hSep⟩ := exists_scaled_halfspace_H10_level_separation_energy (n := m+1)
  refine ⟨C,hC,?_⟩
  intro W H hW f hf hH l hl η θ k0 hk0 hθ hdatum P hP R hR hone a b ha hab N
  obtain ⟨v,hv,_hvd⟩ := exists_actual_tangential_datum_upper_cutoff_test
    W H hW f hf hH l hl η θ k0 hk0 hθ hdatum
  obtain ⟨hhi,hstrip,henergy⟩ :=
    native_upper_cutoff_ball_bands N η P R hone k0 a b hk0 ha hab
  have hs := hSep P hP R hR v (a-k0) (b-k0) (sub_nonneg.mpr ha) (by linarith)
  rw [hv,hhi,henergy,hstrip] at hs
  simpa only [show (b-k0)-(a-k0)=b-a by ring] using hs

end WeightedCalderon.CriticalRegularity
