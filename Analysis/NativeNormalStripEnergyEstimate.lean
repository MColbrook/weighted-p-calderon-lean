module

public import NativeNormalStripEnergyBalance
public import NativeStripPrincipalEnergy
public import NativeReferenceBoundarySum
public import NativeCutoffLoadZero

/-! Actual norm-square strip energy bounded by genuine bulk and tail moments.
The original weak flux equation, true native strip/curl/chain rows and
attained-strip coefficient coercivity DERIVE the energy inequality.
Both completed boundary potentials are controlled by their actual bulk
primitive domination and real tail moments, with the exact transverse
factor m. Source zero is used ONLY on the real compact cutoff core.
No energy estimate, boundary trace vanishing or reflected PDE is assumed.
Displayed primitive/coefficient budgets are already constructed by the
separate source/geometry theorems; this generic integration/inequality
does not claim their final physical finite-cover instantiation or DG.
Codex AI; attributed native energy/trace calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem native_full_normal_strip_energy_le_tail_moments {m : ℕ}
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
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0)
    (α CP CR Kη : ℝ)
    (hC : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
      ∀ ξ : Fin (m+1) → ℝ,α*(∑ i,(ξ i)^2) ≤
        ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i)
    (hfcore : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → f x=0)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hKη : 0 ≤ Kη)
    (hηNonneg : ∀ x,0 ≤ η.toFun x)
    (hDη : ∀ l x,|PDE.partialDeriv l η.toFun x| ≤ Kη)
    (hχ : ∀ x,0 ≤ χ.toFun x) (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (P i) x| ≤ CP*wkpBaseCoordinateCLM T x)
    (hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (R i i) x| ≤ CR*wkpBaseCoordinateCLM T x) :
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let q2 : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    α*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2) ≤
      |∑ i,⟪ GQ i (Fin.last m),q2 • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ|+
      2*|∑ i,⟪ wkpBaseCoordinateCLM (Q i),
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η i) (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ|+
      (m : ℝ)*(CR*⟪ trace m T,trace m V2⟫_ℝ+2*CP*Kη*⟪ trace m T,trace m V⟫_ℝ) := by
  have he := native_full_normal_strip_energy_balance A Q S P B H f GQ GS N T R lo k η
    hDT hCurl hweak hzero hmain href hchain hη
  have hc := native_strip_principal_coercivity (nativeNormalSkewCoefficient A B (Fin.last m))
    N T lo k α η hDT hC
  have hb := native_halfspace_reference_boundary_sum_tail_bound S P T R η χ hchain
    CP CR Kη hCP hCR hKη hηNonneg hDη hχ hχ1 hP hR
  have hz := native_normal_strip_scalar_source_terms_zero f T η hfcore
  dsimp only at he hc hb ⊢
  rw [hz.1,hz.2] at he
  simp only [add_zero,mul_zero,zero_add] at he
  have hB := (le_abs_self _).trans hb
  have hG := le_abs_self (∑ i,⟪ GQ i (Fin.last m),
    testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
      wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)
  have hQ := neg_le_abs (∑ i,⟪ wkpBaseCoordinateCLM (Q i),
    testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
    partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1))
      (nativeCutoffDerivativeProduct η i) (Fin.last m) • wkpBaseCoordinateCLM T⟫_ℝ)
  linarith only [he,hc,hB,hG,hQ]

end WeightedCalderon.CriticalRegularity
