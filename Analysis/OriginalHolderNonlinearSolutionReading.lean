module
public import OriginalHolderCoefficientClosedReading
public import OriginalHolderZeroBoundaryCanonicalReading
public import FullHolderZeroShiftReadings
public import FullHolderTrueSpatialDivergenceReading
public import FullHolderNoncriticalZeroNeighborhood
public import ActualFiniteClassicalPFluxWeakSolution
public import ActualFiniteGradientCoordinateReadings
public import ActualC1SameTraceFromFrontierValues
/-! Actual solutions of the nonlinear Banach equation are ORIGINAL weak
Dirichlet solutions. Each coefficient gets ONE genuine C1 representative
before all unknown states. Every small zero-frontier full C2alpha jet
gets an actual compact C2 scalar, true closed-gradient reading,
noncriticality and the ALL-W01p weak equation with the original trace.
No solution/PDE/derivative or infinite-smoothness certificate is input.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolder_nonlinear_zero_actual_weak_reading
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ) (hp : 1<p)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (coefficient : OriginalHolder1 D a) :
    ∃ Gamma : E → ℝ,
      ContDiff ℝ 1 Gamma ∧ HasCompactSupport Gamma ∧
      (∀ x : closure (D.carrier : Set E),
        Gamma x=holderScalarValue _ coefficient.val.1 x) ∧
      ∀ v : OriginalHolderZero D a,
        ‖holderNormalizedSquaredLength (closure (D.carrier : Set E)) (m+1) a
          B.scalar.val.2.1 B.reciprocal
          (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
            (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
            {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar v).val.2.1‖ < 1 →
        originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1
          (coefficient,v)=0 →
        ∃ F : E → ℝ,
          ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
          EqOn F fBoundary (frontier (D.carrier : Set E)) ∧
          (∀ x : closure (D.carrier : Set E),
            F x=holderScalarValue _
              (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
                (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
                {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar v).val.1 x) ∧
          (∀ i : Fin (m+1),∀ x : closure (D.carrier : Set E),
            gradient F x i=holderScalarValue _
              ((holderFull2Shift (closure (D.carrier : Set E)) (m+1)
                (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
                {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar v).val.2.1 i) x) ∧
          (∀ x∈closure (D.carrier : Set E),gradient F x≠0) ∧
          IsWeakSolution D.carrier p Gamma F (gradient F) ∧
          SameTrace D.carrier p F fBoundary (gradient F) (gradient fBoundary) := by
  let Gamma := Classical.choose (originalHolderCoefficient_actual_compact_C1_reading D a coefficient)
  have hGammaData := Classical.choose_spec
    (originalHolderCoefficient_actual_compact_C1_reading D a coefficient)
  have hGamma : ContDiff ℝ 1 Gamma := hGammaData.1
  have hGammac : HasCompactSupport Gamma := hGammaData.2.1
  have hGammaValue : ∀ x : closure (D.carrier : Set E),
      Gamma x=holderScalarValue _ coefficient.val.1 x := hGammaData.2.2.1
  refine ⟨Gamma,hGamma,hGammac,hGammaValue,?_⟩
  intro v hNorm hZero
  let H := Classical.choose (originalHolderZero_actual_compact_C2_reading D a v)
  have hHData := Classical.choose_spec (originalHolderZero_actual_compact_C2_reading D a v)
  have hH : ContDiff ℝ 2 H := hHData.1
  have hHc : HasCompactSupport H := hHData.2.1
  have hHValue : ∀ x : closure (D.carrier : Set E),
      H x=holderScalarValue _ v.val.val.1 x := hHData.2.2.1
  have hHDerivative : ∀ x : closure (D.carrier : Set E),fderiv ℝ H x=
      ∑ i : Fin (m+1),holderScalarValue _ (v.val.val.2.1 i) x •
        (EuclideanSpace.proj i : E →L[ℝ] ℝ) := hHData.2.2.2.1
  have hHBoundary : EqOn H (fun _ => 0) (frontier (D.carrier : Set E)) := hHData.2.2.2.2
  let F : E → ℝ := fun y => B.psi y+H y
  let f := holderFull2Shift (closure (D.carrier : Set E)) (m+1)
    (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
    {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar v
  have hF : ContDiff ℝ 2 F := (B.smooth.of_le (by simp)).add hH
  have hFValue (x : closure (D.carrier : Set E)) :
      F x=holderScalarValue _ f.val.1 x := by
    change B.psi x+H x=holderScalarValue _ f.val.1 x
    rw [← B.scalar_value x,hHValue x]
    exact (holderFull2Shift_value _ _ _ _ _ _ _ B.scalar v x).symm
  have hHGradient (i : Fin (m+1)) (x : closure (D.carrier : Set E)) :
      gradient H x i=holderScalarValue _ (v.val.val.2.1 i) x := by
    exact Nonlinear.actual_gradient_coordinate_of_fderiv_eq_sum H x
      (fun j => holderScalarValue _ (v.val.val.2.1 j) x) (hHDerivative x) i
  have hGradientAdd : gradient F=(fun y => gradient B.psi y+gradient H y) := by
    funext y
    have hSum : HasFDerivAt F (fderiv ℝ B.psi y+fderiv ℝ H y) y :=
      (B.smooth.differentiable (by simp) y).hasFDerivAt.add
        ((hH.differentiable (by norm_num) y).hasFDerivAt)
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F y)=_
    rw [hSum.fderiv]
    simp only [gradient,map_add]
  have hFGradient (i : Fin (m+1)) (x : closure (D.carrier : Set E)) :
      gradient F x i=holderScalarValue _ (f.val.2.1 i) x := by
    calc
      gradient F x i=gradient B.psi x i+gradient H x i := by rw [hGradientAdd]; rfl
      _=holderScalarValue _ (B.scalar.val.2.1 i) x+
          holderScalarValue _ (v.val.val.2.1 i) x := by
        exact congrArg₂ (fun b h : ℝ => b+h)
          (B.scalar_gradient i x).symm (hHGradient i x)
      _=holderScalarValue _ (f.val.2.1 i) x :=
        (holderFull2Shift_gradient_value _ _ _ _ _ _ _ B.scalar v i x).symm
  have hNonzero : ∀ x∈closure (D.carrier : Set E),gradient F x≠0 := by
    intro x hx hz
    have hPositive := holderSquaredLength_pos_of_normalized_small
      (closure (D.carrier : Set E)) (m+1) a B.scalar.val.2.1 B.reciprocal
      f.val.2.1 hNorm ⟨x,hx⟩ (B.positive ⟨x,hx⟩) (B.reciprocal_value ⟨x,hx⟩)
    have hCoordinates (i : Fin (m+1)) :
        holderScalarValue _ (f.val.2.1 i) ⟨x,hx⟩=0 := by
      exact (hFGradient i ⟨x,hx⟩).symm.trans
        (congrArg (fun z : E => z i) hz)
    have hImpossible : (0 : ℝ)<0 := by
      simpa only [hCoordinates,zero_pow (by decide : (2:ℕ)≠0),
        Finset.sum_const_zero] using hPositive
    exact (lt_irrefl (0 : ℝ)) hImpossible
  have hBoundary : EqOn F fBoundary (frontier (D.carrier : Set E)) := by
    intro x hx
    change B.psi x+H x=fBoundary x
    exact (congrArg (fun h : ℝ => B.psi x+h) (hHBoundary hx)).trans
      ((add_zero (B.psi x)).trans (B.boundary hx))
  have hCoefficientRead : EqOn Gamma
      (fun y => holderScalarValue (closure (D.carrier : Set E)) coefficient.val.1
        (originalHolderClosureRetraction D y)) (D.carrier : Set E) := by
    intro y hy
    have h := hGammaValue (originalHolderClosureRetraction D y)
    rw [originalHolderClosureRetraction_coe D hy] at h
    exact h
  have hFRead : EqOn F
      (fun y => holderScalarValue (closure (D.carrier : Set E)) f.val.1
        (originalHolderClosureRetraction D y)) (D.carrier : Set E) := by
    intro y hy
    have h := hFValue (originalHolderClosureRetraction D y)
    rw [originalHolderClosureRetraction_coe D hy] at h
    exact h
  have hActual := actual_spatial_divergence_of_true_holder_jet
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a p coefficient f
    B.scalar.val.2.1 B.reciprocal B.power0 B.power1
    B.positive B.reciprocal_value B.power0_value B.power1_value
    Gamma F hF hCoefficientRead hFRead hNorm
  have hDiv : ∀ x∈(D.carrier : Set E),
      PDE.divergence (fun y => flux p (Gamma y) (gradient F y)) x=0 := by
    intro x hx
    have hMap := congrArg (fun Q : OriginalHolderScalar D a =>
      holderScalarValue (closure (D.carrier : Set E)) Q (originalHolderClosureRetraction D x))
      (holderNonlinearDirichletMap_apply_shift (closure (D.carrier : Set E)) (m+1)
        (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
        {x | (x : E)∈frontier (D.carrier : Set E)}
        p B.scalar B.reciprocal B.power0 B.power1 coefficient v)
    have hPoint : holderScalarValue (closure (D.carrier : Set E))
        (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1
          (coefficient,v)) (originalHolderClosureRetraction D x)=0 := by
      rw [hZero]
      rfl
    exact (hActual x hx).symm.trans (hMap.symm.trans hPoint)
  refine ⟨F,hF,B.compact.add hHc,hBoundary,hFValue,hFGradient,hNonzero,?_,?_⟩
  · exact Nonlinear.actual_C1_weighted_pflux_classical_isWeakSolution
      D p hp Gamma F hGamma hF (fun x hx => hNonzero x (subset_closure hx)) hDiv
  · exact actual_C1_sameTrace_of_eqOn_frontier D p hp F fBoundary
      (hF.of_le (by norm_num)) (hfBoundary.of_le (by simp)) hBoundary

end WeightedCalderon.HolderBanach
end
