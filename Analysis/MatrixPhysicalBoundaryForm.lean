module
public import MatrixHarmonicProjection
public import MatrixBoundaryEnergy

/-! Actual bounded smooth-SPD Dirichlet-to-Neumann form on the genuine
physical fractional H^(1/2) graph. A bounded lift and the constructed
native harmonic projection give an actual bounded Dirichlet map. The
literal bounded matrix-gradient energy then gives a CLM to the true
strong dual. Weak equations, actual physical trace and uniqueness prove
its independence of the lift and identify compact boundary data with
the true negative-divergence source correction.
New proof assembly: Codex AI. Attributed real
physical fractional lifting, native forms and Lax--Milgram reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
variable (D : SmoothBoundedDomain (m+1))
variable (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
variable {α : ℝ} (hA : AEUniformlyElliptic A α)

 def matrixPhysicalDirichletMap : BoundaryData D 2 →L[ℝ] H¹((D.carrier : Set (Space (m+1)))) :=
  (nativeMatrixH1HarmonicProjection (Nat.zero_lt_succ m) D.bounded A hA).comp (physicalHilbertLifting D)

 theorem matrixPhysicalDirichletMap_weak (F : BoundaryData D 2)
    (v : H¹₀((D.carrier : Set (Space (m+1))))) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) (matrixPhysicalDirichletMap D A hA F) v=0 :=
  nativeMatrixH1HarmonicProjection_weak (Nat.zero_lt_succ m) D.bounded A hA _ v

 theorem matrixPhysicalDirichletMap_trace (F : BoundaryData D 2) :
    physicalTraceTwo D (matrixPhysicalDirichletMap D A hA F)=physicalBoundaryValueTwo D F :=
  (nativeMatrixH1HarmonicProjection_trace D A hA _).trans (physicalTraceTwo_lifting D F)

 theorem matrixPhysicalDirichletMap_eq_of_weak_trace
    (F : BoundaryData D 2) (U : H¹((D.carrier : Set (Space (m+1)))))
    (ht : physicalTraceTwo D U=physicalBoundaryValueTwo D F)
    (hw : ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v=0) :
    matrixPhysicalDirichletMap D A hA F=U := by
  exact (nativeMatrixH1HarmonicProjection_unique D A hA (physicalHilbertLifting D F) U
    (ht.trans (physicalTraceTwo_lifting D F).symm) hw).symm

 def matrixPhysicalBoundaryForm : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  let H := matrixPhysicalDirichletMap D A hA
  ((ContinuousLinearMap.compL ℝ (BoundaryData D 2) H¹((D.carrier : Set (Space (m+1)))) ℝ).flip H).comp
    ((nativeH1MatrixForm A).comp H)

 theorem matrixPhysicalBoundaryForm_apply (F H : BoundaryData D 2) :
    matrixPhysicalBoundaryForm D A hA F H=
      nativeH1MatrixEnergy A (matrixPhysicalDirichletMap D A hA F) (matrixPhysicalDirichletMap D A hA H) := rfl

 theorem matrixPhysicalBoundaryForm_symmetric (hSym : AESymmetricCoefficient A) (F H : BoundaryData D 2) :
    matrixPhysicalBoundaryForm D A hA F H=matrixPhysicalBoundaryForm D A hA H F :=
  nativeH1MatrixEnergy_symmetric A hSym _ _

 theorem matrixPhysicalBoundaryForm_extension
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m+1)))))
    (htU : physicalTraceTwo D U=physicalBoundaryValueTwo D F)
    (htV : physicalTraceTwo D V=physicalBoundaryValueTwo D H)
    (hwU : ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v=0)
    (hwV : ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) V v=0) :
    matrixPhysicalBoundaryForm D A hA F H=nativeH1MatrixEnergy A U V := by
  rw [matrixPhysicalBoundaryForm_apply,matrixPhysicalDirichletMap_eq_of_weak_trace D A hA F U htU hwU,
    matrixPhysicalDirichletMap_eq_of_weak_trace D A hA H V htV hwV]

 theorem matrixPhysicalBoundaryForm_compact_lifts
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {β : ℝ} (hGell : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) β)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hGell
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (matrixBoundaryDirichletState D G hG hGell φ) (matrixBoundaryDirichletState D G hG hGell ψ) := by
  apply matrixPhysicalBoundaryForm_extension
  · exact (matrixBoundaryDirichletState_trace D G hG hGell φ).trans
      (physicalBoundaryValueTwo_fractionalTraceTwo D (compactBoundaryLift D φ)).symm
  · exact (matrixBoundaryDirichletState_trace D G hG hGell ψ).trans
      (physicalBoundaryValueTwo_fractionalTraceTwo D (compactBoundaryLift D ψ)).symm
  · exact matrixBoundaryDirichletState_weak D G hG hGell φ
  · exact matrixBoundaryDirichletState_weak D G hG hGell ψ

end WeightedCalderon.GreenSource
