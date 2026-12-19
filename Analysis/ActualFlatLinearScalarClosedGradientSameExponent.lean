module
public import ActualFlatLinearClosedGradientSameExponent
public import ActualFlatHolderScalarVectorForcing
import Mathlib.Tactic
/-! The actual local scalar Dirichlet PDE yields a weak gradient Holder
with the SAME prescribed exponent on the true halfball closure. The
source-to-divergence forcing, cutoff, local test equation and preliminary
gradient bound are DERIVED. No source derivative or regularity
certificate is assumed. Mathlib/PDEAtlas and separately reviewed
project flat-gradient proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_flat_linear_scalar_closed_gradient_same_exponent
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0 < R) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    {K M γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) (nativeClosedUpperBall P0 (4*R)))
    (hPos : ∀ y ∈ nativeClosedUpperBall P0 (4*R),Matrix.PosDef (fun i j => A i j y))
    (hAbound : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ i j,‖A i j y‖ ≤ Λ)
    (hell : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (hArep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P0 R → f0 x=f x)
    (hf : HolderOnWith M γ f (nativeClosedUpperBall P0 (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ (r : ℝ) (C : ℝ≥0)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/256 ∧
      (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ i,HolderOnWith C γ (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r)) := by
  classical
  obtain ⟨F,Fr,Cf,hF,hFr,hForcing⟩ :=
    exists_actual_flat_holder_scalar_vector_forcing P0 hP0 hR f
      hγ0 hγ1.le hf f0 hf0
  have hR1 : 0<R/16 := by positivity
  have hScale : 4*(R/16)=R/4 := by ring
  have hRoom : nativeClosedUpperBall P0 (4*(R/16))⊆
      nativeClosedUpperBall P0 (4*R) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hd : dist x P0<4*(R/16) := hx.2
    change dist x P0<4*R
    linarith only [hd,hR]
  have hLocal : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P0 (4*(R/16)) →
          wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2
            (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V=
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ := by
    intro V hV
    have hVsmall : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P0 (R/4) → baseCoordCLM V x=0 := by
      simpa only [hScale] using! hV
    have hVlarge : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P0 (4*R) →
          wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2
            (HalfSpace.upper (m+1))) x=0 := by
      filter_upwards [hV] with x hVx hNot
      apply hVx
      intro hx
      apply hNot
      have hd : dist x P0<4*(R/16) := hx
      change dist x P0<4*R
      linarith only [hd,hR]
    exact (hWeak V hVlarge).trans (hForcing V hVsmall).symm
  have hFsmall : ∀ i,HolderOnWith Cf γ (Fr i)
      (nativeClosedUpperBall P0 (4*(R/16))) := by
    intro i
    simpa only [hScale] using hFr i
  obtain ⟨r,C,G,hr,hrR,hGC,hGAE,hGH⟩ :=
    exists_actual_flat_linear_closed_gradient_same_exponent hq2 hq P0 hP0 hR1
      hα hΛ hγ0 hγ1 A (fun i j => (hA i j).mono hRoom)
      (fun y hy => hPos y (hRoom hy))
      (fun y hy => hAbound y (hRoom hy))
      (fun y hy => hell y (hRoom hy))
      a hArep U F Fr hF hFsmall hLocal
  refine ⟨r,C,G,hr,?_,hGC,hGAE,hGH⟩
  linarith only [hrR]

end WeightedCalderon.CriticalRegularity
