module

public import NativeTailTraceDerivativePairing

/-! Completed reference cancellation with genuine TAIL moments.
BOTH surviving boundary potentials are retained and bounded by the actual
lower-tail trace moments. The signed eta*D_i eta test uses a proved
nonnegative smooth majorant; it is not falsely treated as nonnegative.
The true completed Green cancellation is the only boundary identity.
This is an auxiliary numerical bound from displayed actual bulk primitive
domination; their source construction is separate, not a final PDE premise.
Codex AI; attributed native Green/order/L2 reuse.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_reference_bulk_cancellation_tail_bound {m : ℕ}
    (S T P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x≠0 →
      ∀ j,wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        wkpBaseCoordinateCLM (R j) x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x)
    (CP CR K : ℝ) (hCP : 0≤CP) (hCR : 0≤CR) (hK : 0≤K)
    (hη : ∀ x,0≤η.toFun x)
    (hDη : ∀ j x,|PDE.partialDeriv j η.toFun x|≤K)
    (hχ : ∀ x,0≤χ.toFun x) (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤CP*wkpBaseCoordinateCLM T x)
    (hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM (R i) x|≤CR*wkpBaseCoordinateCLM T x) :
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    |-(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i)-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (R (Fin.last m)),
        wkpBaseCoordinateCLM V2⟫_ℝ)+
      2*(⟪wkpBaseCoordinateCLM S,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
        ⟪wkpBaseCoordinateCLM S,
          testFunctionLpTop (Ω := HalfSpace.upper (m+1))
            (nativeCutoffDerivativeProduct η (Fin.last m)) •
            wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)|≤
      CR*⟪trace m T,trace m V2⟫_ℝ+2*CP*K*⟪trace m T,trace m V⟫_ℝ := by
  have hχ2 : ∀ x,(squaredCutoff η).toFun x≠0 → χ.toFun x=1 := by
    intro x hx
    apply hχ1 x
    intro hz
    apply hx
    change η.toFun x*η.toFun x=0
    rw [hz,zero_mul]
  have hη2 : ∀ x,0≤(squaredCutoff η).toFun x := by
    intro x
    change 0≤η.toFun x*η.toFun x
    exact mul_self_nonneg _
  have hr := native_halfspace_potential_pair_abs_le_tail_moment
    (R i) T (squaredCutoff η) χ CR hCR hη2 hχ hχ2 hR
  have hp := native_halfspace_potential_derivative_pair_abs_le_tail_moment
    P T η χ CP K hCP hK hη hχ hχ1 hDη hP i
  dsimp only
  rw [native_halfspace_reference_bulk_cancellation S T P R η i hi hchain]
  calc
    _≤|⟪trace m (R i),
        trace m (globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩)⟫_ℝ|+
      2*|⟪trace m P,trace m (globalTestFunctionToUpperH1Linear m
        ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ| := by
      simpa only [abs_mul,abs_of_nonneg (show 0≤(2 : ℝ) by norm_num)] using abs_add_le
        (⟪trace m (R i),trace m (globalTestFunctionToUpperH1Linear m
          ⟨squaredCutoff η,subset_univ _⟩)⟫_ℝ)
        (2*(⟪trace m P,trace m (globalTestFunctionToUpperH1Linear m
          ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩)⟫_ℝ))
    _≤_ := by nlinarith only [hr,hp]

end WeightedCalderon.CriticalRegularity
