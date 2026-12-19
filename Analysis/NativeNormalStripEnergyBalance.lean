module

public import NativeStripLoadPairing
public import NativeNormalCrossReduction
public import NativeReferenceBoundaryCancellation

/-! Exact full normal strip ENERGY identity with both boundary corrections.
The genuine original native flux equation, zero-trace flux difference and
actual main/reference derivative rows derive the all-H1 normal equation.
Its real squared-cutoff test, true position-curl load pairing and completed
Green formula yield the identity. No energy bound, reflected equation or
vanishing reference trace is assumed. The displayed strip/curl/primitive
rows are the concrete outputs of the actual source constructions.
This auxiliary identity is prior to numerical coercivity/Young and DG.
Codex AI; attributed native source/Green/strip calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

theorem native_full_normal_strip_energy_balance {m : ℕ}
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (Q S P : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hDT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      ∀ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex (m+1) l) N x else 0)
    (hCurl : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i) x-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)) x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) N x*
            nativeFullReferencePositionRow B H GS (Fin.last m) i i x-
          wkpCoordinateCLM (singleDerivIndex (m+1) i) N x*
            nativeFullReferencePositionRow B H GS (Fin.last m) i (Fin.last m) x else 0)
    (hweak : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∑ i,⟪ wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪ f,baseCoordCLM v⟫_ℝ)
    (hzero : ∀ i,Q i-S i ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (hmain : ∀ i,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+GQ i (Fin.last m))
    (href : ∀ i l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S i)=
      multiplicationCoefficientOperator B i (Fin.last m)
        (wkpCoordinateCLM (singleDerivIndex (m+1) l) N)+
        (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H (Fin.last m) l j))+GS i l)
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      ∀ i l,wkpBaseCoordinateCLM (S i) x*wkpCoordinateCLM (singleDerivIndex (m+1) l) T x=
        wkpBaseCoordinateCLM (R i l) x-wkpCoordinateCLM (singleDerivIndex (m+1) l) (P i) x)
    (hη : ∀ y : EuclideanSpace ℝ (Fin m),
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0) :
    let q2 : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
    -(∑ i,⟪ ∑ j,multiplicationCoefficientOperator
        (nativeNormalSkewCoefficient A B (Fin.last m)) i j
          (wkpCoordinateCLM (singleDerivIndex (m+1) j) N),
        q2 • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)=
      (∑ i,⟪ GQ i (Fin.last m),q2 • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)+
        ⟪ f,q2 • wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
        2*(∑ i,⟪ wkpBaseCoordinateCLM (Q i),
          testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
            wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
          partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
            (nativeCutoffDerivativeProduct η i) (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ)+
        2*⟪ f,testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η (Fin.last m)) • wkpBaseCoordinateCLM T⟫_ℝ+
        ∑ i : Fin (m+1),if i=Fin.last m then 0 else
          ⟪ trace m (R i i),trace m V2⟫_ℝ+
            2*⟪ trace m (P i),trace m
              (globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ := by
  classical
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let q2 : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
  let C := nativeNormalSkewCoefficient A B (Fin.last m)
  let L := nativeFullNormalLoad B H f GQ GS (Fin.last m)
  let DT := fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) T
  let Z := fun i => (∑ j,multiplicationCoefficientOperator C i j
    (wkpCoordinateCLM (singleDerivIndex (m+1) j) N))+L i
  let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
  have hq2 (X : DerivLp (m+1) 2 (HalfSpace.upper (m+1))) : q2 • X=q • (q • X) := by
    change testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (TestFunction.mul η η) • X=_
    rw [testFunctionLpTop_mul,← lpSMul_top_top_two_assoc]
  have hbalance := native_allH1_squaredCutoff_balance C N L
    (native_full_normal_matrix_equation A B Q S N H f GQ GS hweak
      (fun i _hi => hzero i) hmain href) T η
  change (∑ i,⟪ Z i,q • (q • DT i)⟫_ℝ)=
    -2*(∑ i,⟪ Z i,q •
      (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T)⟫_ℝ) at hbalance
  simp_rw [← hq2] at hbalance
  have hcrossEq (i : Fin (m+1)) :
      q • (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T)=
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
        wkpBaseCoordinateCLM T := by
    rw [nativeCutoffDerivativeProduct_LpTop,← lpSMul_top_top_two_assoc]
  simp_rw [hcrossEq] at hbalance
  have hZ (i : Fin (m+1)) : Z i=
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i-S i)+
        (if i=Fin.last m then f+∑ l,wkpCoordinateCLM (singleDerivIndex (m+1) l) (S l) else 0) :=
    native_full_normal_flux_row_as_difference A B Q S N H f GQ GS (Fin.last m) hmain href i
  have hcross := native_halfspace_combined_cross_reference_reduction Q S T f hzero η hη
  dsimp only at hcross
  simp_rw [← hZ] at hcross
  have hload := native_full_normal_strip_load_pairing B H f GQ GS N T R lo k η hDT hCurl
  change (∑ i,⟪ L i,q2 • DT i⟫_ℝ)=_ at hload
  have hB (i : Fin (m+1)) :
      -⟪ wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i)-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)),
        wkpBaseCoordinateCLM V2⟫_ℝ+
        2*(⟪ wkpBaseCoordinateCLM (S i),
          testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) • DT (Fin.last m)⟫_ℝ-
          ⟪ wkpBaseCoordinateCLM (S i),
            testFunctionLpTop (Ω := HalfSpace.upper (m+1))
              (nativeCutoffDerivativeProduct η (Fin.last m)) • DT i⟫_ℝ)=
      if i=Fin.last m then 0 else
        ⟪ trace m (R i i),trace m V2⟫_ℝ+
          2*⟪ trace m (P i),trace m
            (globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ := by
    by_cases hi : i=Fin.last m
    · subst i
      simp only [ite_true,sub_self,inner_zero_left,neg_zero,mul_zero,zero_add]
    · rw [if_neg hi]
      exact native_halfspace_reference_bulk_cancellation (S i) T (P i) (R i) η i hi
        (by filter_upwards [hchain] with x hx;exact fun h => hx h i)
  have hBsum := congrArg (fun g : Fin (m+1) → ℝ => ∑ i,g i) (funext hB)
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at hBsum
  dsimp only at hload ⊢
  simp only [Z,inner_add_left,Finset.sum_add_distrib] at hbalance hcross
  dsimp only [C,L,DT,q2,V2] at hbalance hload hcross hBsum ⊢
  linarith only [hbalance,hload,hcross,hBsum]

end WeightedCalderon.CriticalRegularity
