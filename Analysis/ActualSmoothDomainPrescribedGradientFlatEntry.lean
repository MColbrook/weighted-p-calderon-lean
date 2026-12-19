module
public import ActualFlatLinearClosedGradientSameExponent
/-! Local representatives suffice for the sharp flat gradient theorem.
Only the coefficients and vector force on the true closed upper patch are
replaced; the native classes, state and tested equation are exactly retained.
Attributed sharp flat theorem and Mathlib AE calculus are reused.
New assembly: Codex AI. -/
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

theorem exists_actual_flat_closed_gradient_of_local_representatives
    {m : ℕ} {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0 < R) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    {K M γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) (nativeClosedUpperBall P0 (4*R)))
    (hPos : ∀ y ∈ nativeClosedUpperBall P0 (4*R),
      Matrix.PosDef (fun i j => A i j y))
    (hAbound : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ i j,‖A i j y‖ ≤ Λ)
    (hell : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (hArep : ∀ i j,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ nativeClosedUpperBall P0 (4*R) → a i j y=A i j y)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ i,∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ nativeClosedUpperBall P0 (4*R) → F i y=f i y)
    (hf : ∀ i,HolderOnWith M γ (f i) (nativeClosedUpperBall P0 (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (r : ℝ) (C : ℝ≥0)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/16 ∧
      (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ i,HolderOnWith C γ (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r)) := by
  classical
  let S := nativeClosedUpperBall P0 (4*R)
  let At (i j : Fin (m+1)) (y : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
    if y∈S then A i j y else a i j y
  let ft (i : Fin (m+1)) (y : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
    if y∈S then f i y else F i y
  have hAt (i j : Fin (m+1)) :
      HolderOnWith K γ (At i j) (nativeClosedUpperBall P0 (4*R)) := by
    intro x hx y hy
    simpa only [At,S,if_pos hx,if_pos hy] using hA i j x hx y hy
  have hft (i : Fin (m+1)) :
      HolderOnWith M γ (ft i) (nativeClosedUpperBall P0 (4*R)) := by
    intro x hx y hy
    simpa only [ft,S,if_pos hx,if_pos hy] using hf i x hx y hy
  have hAtRep (i j : Fin (m+1)) :
      (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] At i j := by
    filter_upwards [hArep i j] with y hy
    dsimp only [At]
    split_ifs with hys
    · exact hy hys
    · rfl
  have hftRep (i : Fin (m+1)) :
      (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] ft i := by
    filter_upwards [hF i] with y hy
    dsimp only [ft]
    split_ifs with hys
    · exact hy hys
    · rfl
  apply exists_actual_flat_linear_closed_gradient_same_exponent hq2 hq P0 hP0
    hR hα hΛ hγ0 hγ1 At hAt
    (fun y hy => by simpa only [At,S,if_pos hy] using hPos y hy)
    (fun y hy i j => by simpa only [At,S,if_pos hy] using hAbound y hy i j)
    (fun y hy ξ => by simpa only [At,S,if_pos hy] using hell y hy ξ)
    a hAtRep U F ft hftRep hft hWeak

end WeightedCalderon.CriticalRegularity
