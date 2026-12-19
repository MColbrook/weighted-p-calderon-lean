module

public import NativeNormalStripEnergyEstimate
public import NativeNormalBulkPairing
public import NativeCompactStripTraceAbsorption

/-! Complete actual native lower-strip Caccioppoli from the original weak law.
Every bulk and BOTH boundary tail pairings is derived from genuine
finite-lower-set norm/product/support calculus. Two explicit quarter
Young absorptions yield the literal half-principal bound and displayed
coefficient constants. No desired energy/Caccioppoli, norm, trace or
recurrence estimate is assumed. The measured set is exactly compact
support intersect {N<k}; no whole-ball error replaces it.
Actual source constructors prove the displayed coordinate rows and raw
constitutive coefficient caps separately. Final source-uniform/radius
specialization and boundary De Giorgi remain subsequent obligations.
Codex AI; attributed native source/trace/Young calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

theorem native_full_normal_strip_caccioppoli {m : ℕ}
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (Q S P : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (lo k : ℝ) (hlok : lo ≤ k)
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
    (α σ CP CR CQ CG K1 K2 : ℝ)
    (hα : 0 < α) (hσ : 0 < σ) (hCP : 0 ≤ CP) (hCR : 0 ≤ CR)
    (hCQ : 0 ≤ CQ) (hCG : 0 ≤ CG) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hC : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
      lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
      ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,(ξ i)^2) ≤
        ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i)
    (hfcore : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → f x=0)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hηrange : ∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1)
    (hχrange : ∀ x,0 ≤ χ.toFun x ∧ χ.toFun x ≤ 1)
    (hDη : ∀ l x,|PDE.partialDeriv l η.toFun x| ≤ K1)
    (hDDη : ∀ i j x,|PDE.partialDeriv j (PDE.partialDeriv i η.toFun) x| ≤ K2)
    (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (P i) x| ≤ CP*wkpBaseCoordinateCLM T x)
    (hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      ∀ i,i ≠ Fin.last m → |wkpBaseCoordinateCLM (R i i) x| ≤ CR*wkpBaseCoordinateCLM T x)
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hQcap : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ nativeCompactLowerSet N k η →
      ‖wkpBaseCoordinateCLM (Q i) x‖ ≤ CQ)
    (hGcap : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ nativeCompactLowerSet N k η →
      ‖GQ i (Fin.last m) x‖ ≤ CG) :
    let E := nativeCompactLowerSet N k η
    let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η;
    (α*σ)/2*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2) ≤
      ((((m+1 : ℕ) : ℝ)*(CG+2*CQ*K1))^2+((m : ℝ)*(CR+2*CP*K1))^2)*μ0.real E/(α*σ)+
        2*((m+1 : ℕ) : ℝ)*CQ*(K1^2+K2)*(k-lo)*μ0.real E+
        2*(m : ℝ)*(k-lo)*K1*(CR+CP*K1)*μ0.real E := by
  let E := nativeCompactLowerSet N k η
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let Y : PiLp 2 (fun _ : Fin (m+1) => DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :=
    WithLp.toLp 2 (fun i => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T)
  have hYsq : (∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)=‖Y‖^2 :=
    (PiLp.norm_sq_eq_of_L2 _ Y).symm
  have hηabs : ∀ x,|η.toFun x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηrange x).1];exact (hηrange x).2
  have hχabs : ∀ x,|χ.toFun x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hχrange x).1];exact (hχrange x).2
  have hEnergy := native_full_normal_strip_energy_le_tail_moments A Q S P B H f GQ GS N T R lo k η
    hDT hCurl hweak hzero hmain href hchain hη (α*σ) CP CR K1 hC hfcore χ
    hCP hCR hK1 (fun x => (hηrange x).1) hDη (fun x => (hχrange x).1) hχ1 hP hR
  obtain ⟨hE,hμE⟩ := nativeCompactLowerSet_measurable_finite N k η
  obtain ⟨hTcap,hTzero,hDZero⟩ := native_compact_lower_strip_height_support N T lo k hlok η hT hDT
  have hBulk := native_normal_bulk_pairings_finite_lower_set T
    (fun i => wkpBaseCoordinateCLM (Q i)) (fun i => GQ i (Fin.last m)) η E hE hμE
    CQ CG (k-lo) K1 K2 hCQ hCG (sub_nonneg.mpr hlok) hK1 hK2 hηabs hDη hDDη hQcap hGcap
    (hTcap.mono (fun x hx h => by rw [Real.norm_eq_abs];exact (hx h).2)) hTzero
    (fun i => hDZero.mono (fun x hx h he => hx h he i))
  have hBoundary := native_halfspace_compact_strip_trace_quarter_absorption N T η χ lo k hlok
    α σ CP CR K1 hα hσ hCP hCR hK1 hηabs hχabs hχ1 (hDη (Fin.last m)) hT hDT
  have hYoung := real_sqrt_measure_young (α*σ)
    (((m+1 : ℕ) : ℝ)*(CG+2*CQ*K1)) (μ0.real E) ‖Y‖ (mul_pos hα hσ) measureReal_nonneg
  dsimp only at hEnergy hBulk hBoundary ⊢
  rw [hYsq] at hEnergy hBoundary ⊢
  have hBoth := add_le_add hBulk.1 (mul_le_mul_of_nonneg_left hBulk.2 (by norm_num : (0 : ℝ) ≤ 2))
  have hBefore := add_le_add hBoth hBoundary
  have hCombined := hEnergy.trans hBefore
  have hFrac : ((((m+1 : ℕ) : ℝ)*(CG+2*CQ*K1))^2*μ0.real E/(α*σ)+
      ((m : ℝ)*(CR+2*CP*K1))^2*μ0.real E/(α*σ))=
      ((((m+1 : ℕ) : ℝ)*(CG+2*CQ*K1))^2+((m : ℝ)*(CR+2*CP*K1))^2)*μ0.real E/(α*σ) := by ring
  dsimp only [Y,q,E,μ0] at hCombined hYoung hFrac ⊢
  nlinarith only [hCombined,hYoung,hFrac]

end WeightedCalderon.CriticalRegularity
