module
public import NativeH1MatrixEnergy

/-! Genuine bounded harmonic projection for a native uniformly elliptic
matrix. Actual Lax--Milgram solves the dual load of ANY H1 lift; subtracting
that H10 correction constructs a homogeneous H1 state. Its true zero-trace
difference and physical-trace uniqueness are proved. No solution or DN
operator is supplied as a certificate.
New proof assembly: Codex AI. Attributed real
native bounded forms, Poincare coercivity and Lax--Milgram reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem PDE.Analysis.Variational
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (Space n)}

 def nativeH1MatrixForm (A : Fin n → Fin n → DerivLp n ∞ Ω) :
    H¹(Ω) →L[ℝ] H¹(Ω) →L[ℝ] ℝ :=
  variableCoeffFormOf H¹(Ω) H¹(Ω)
    (fun j => wkpCoordinateCLM (singleDerivIndex n j))
    (fun j U => wkpCoordinateCLM_norm_le _ U)
    (fun i => wkpCoordinateCLM (singleDerivIndex n i))
    (fun i U => wkpCoordinateCLM_norm_le _ U)
    (multiplicationCoefficientOperator A)

 theorem nativeH1MatrixForm_apply (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (U V : H¹(Ω)) : nativeH1MatrixForm A U V=nativeH1MatrixEnergy A U V := rfl

 def nativeMatrixH1Correction (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α) :
    H¹(Ω) →L[ℝ] H¹₀(Ω) :=
  (solveCLM (V := H¹₀(Ω)) (variableCoeffForm (multiplicationCoefficientOperator A))
    (variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
      (integratedElliptic_multiplication_of_ae A hA))).comp
        (interiorVariableCoeffForm (multiplicationCoefficientOperator A))

 theorem nativeMatrixH1Correction_weak (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (U : H¹(Ω)) (v : H¹₀(Ω)) :
    variableCoeffForm (multiplicationCoefficientOperator A) (nativeMatrixH1Correction hn hΩb A hA U) v=
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  let hc := variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
    (integratedElliptic_multiplication_of_ae A hA)
  let ell := interiorVariableCoeffForm (multiplicationCoefficientOperator A) U
  change B (solveCLM (V := H¹₀(Ω)) B hc ell) v=ell v
  simpa only [solveCLM_apply] using solve.isWeakSolution B hc ell v

 def nativeMatrixH1HarmonicProjection (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α) :
    H¹(Ω) →L[ℝ] H¹(Ω) :=
  ContinuousLinearMap.id ℝ H¹(Ω)-h10SubtypeL.comp (nativeMatrixH1Correction hn hΩb A hA)

 theorem nativeMatrixH1HarmonicProjection_weak (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (U : H¹(Ω)) (v : H¹₀(Ω)) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator A)
      (nativeMatrixH1HarmonicProjection hn hΩb A hA U) v=0 := by
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A)
    (U-h10SubtypeL (nativeMatrixH1Correction hn hΩb A hA U)) v=0
  rw [map_sub,ContinuousLinearMap.sub_apply,interiorVariableCoeffForm_h10SubtypeL,
    nativeMatrixH1Correction_weak,sub_self]

 theorem nativeMatrixH1HarmonicProjection_sub_mem_H10 (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (U : H¹(Ω)) : nativeMatrixH1HarmonicProjection hn hΩb A hA U-U ∈
      (h10SubmoduleOn (n := n) (Ω := Ω)).toSubmodule := by
  have hm := (h10SubmoduleOn (n := n) (Ω := Ω)).toSubmodule.neg_mem
    (nativeMatrixH1Correction hn hΩb A hA U).property
  convert hm using 1
  change U-(nativeMatrixH1Correction hn hΩb A hA U).val-U=
    -(nativeMatrixH1Correction hn hΩb A hA U).val
  abel

 theorem nativeMatrixH1HarmonicProjection_trace {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α) (U : H¹((D.carrier : Set (Space (m+1))))) :
    physicalTraceTwo D (nativeMatrixH1HarmonicProjection (Nat.zero_lt_succ m) D.bounded A hA U)=
      physicalTraceTwo D U := by
  have hz := (physicalTraceTwo_eq_zero_iff D _).2
    (nativeMatrixH1HarmonicProjection_sub_mem_H10 (Nat.zero_lt_succ m) D.bounded A hA U)
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

 theorem nativeMatrixH1HarmonicProjection_unique {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α) (U W : H¹((D.carrier : Set (Space (m+1)))))
    (htrace : physicalTraceTwo D W=physicalTraceTwo D U)
    (hweak : ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) W v=0) :
    W=nativeMatrixH1HarmonicProjection (Nat.zero_lt_succ m) D.bounded A hA U := by
  let P := nativeMatrixH1HarmonicProjection (Nat.zero_lt_succ m) D.bounded A hA
  have hzmem := (physicalTraceTwo_eq_iff_sub_mem_H10 D W (P U)).mp
    (htrace.trans (nativeMatrixH1HarmonicProjection_trace D A hA U).symm)
  let z : H¹₀((D.carrier : Set (Space (m+1)))) := ⟨W-P U,hzmem⟩
  have hz := matrixDirichletSource_unique (Nat.zero_lt_succ m) D.bounded A hA
    (0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) z (by
      intro v
      change interiorVariableCoeffForm (multiplicationCoefficientOperator A) (W-P U) v=_
      rw [map_sub,ContinuousLinearMap.sub_apply,hweak,
        nativeMatrixH1HarmonicProjection_weak,sub_self,loadFunctional_apply,inner_zero_left])
  apply sub_eq_zero.mp
  change z.val=0
  rw [hz,map_zero]
  rfl

end WeightedCalderon.GreenSource
