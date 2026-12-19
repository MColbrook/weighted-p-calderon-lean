module

public import NativeReferenceBoundaryCancellation
public import NativeHalfspaceBoundaryPairBound

/-! Quantitative estimates for the two RETAINED reference boundary potentials.
Only true local bulk values on an actual compact cutoff are needed.
Completed trace multiplication and the genuine smooth graph trace prove
the local-to-boundary pairing bound; no supplied trace estimate or unknown
gradient C0 is used. The final bound retains both actual boundary L1
cutoff sizes. Their radius budgets and source projection smallness are
separate obligations, not inferred by this auxiliary lemma.
Reuse attributed native trace order/multiplication, Green and L2 proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_trace_test_pair_abs_le {m : ℕ}
    (P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) (D : ℝ)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM P x|≤D) :
    |⟪trace m P,trace m (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩)⟫_ℝ|≤
      D*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue η.toFun y|) := by
  let φ : GlobalTestFunction m := ⟨η,subset_univ _⟩
  have h := native_Hilbert_halfspace_normal_green_abs_le P φ D hP
  rw [native_Hilbert_halfspace_normal_green P φ,abs_neg] at h
  have ht : (trace m (globalTestFunctionToUpperH1Linear m φ) :
      EuclideanSpace ℝ (Fin m)→ℝ)=ᵐ[volume] smoothBoundaryValue η.toFun := by
    rw [trace_smooth]
    exact globalTestFunctionBoundaryLinear_apply_ae m φ
  have heq :
      ⟪trace m P,trace m (globalTestFunctionToUpperH1Linear m φ)⟫_ℝ=
        ∫ y : EuclideanSpace ℝ (Fin m),trace m P y*smoothBoundaryValue η.toFun y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hy]
    ring
  rw [heq]
  exact h

theorem native_halfspace_trace_test_pair_abs_le_of_local_bulk_bound {m : ℕ}
    (P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (D : ℝ) (hD : 0≤D) (hχ : ∀ x,|χ.toFun x|≤1)
    (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤D) :
    |⟪trace m P,trace m (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩)⟫_ℝ|≤
      D*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue η.toFun y|) := by
  let Q := cutoffCLM χ P
  let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  have hQ : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM Q x|≤D := by
    filter_upwards [cutoffCLM_base_apply_ae χ P,hP] with x hx hp
    change wkpBaseCoordinateCLM Q x=χ.toFun x*wkpBaseCoordinateCLM P x at hx
    rw [hx,abs_mul]
    by_cases hz : χ.toFun x=0
    · simpa only [hz,abs_zero,zero_mul] using hD
    · exact (mul_le_mul (hχ x) (hp hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul D)
  have ht : (trace m V : EuclideanSpace ℝ (Fin m)→ℝ)=ᵐ[volume]
      smoothBoundaryValue η.toFun := by
    change (trace m (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩) : _→ℝ)=ᵐ[volume] _
    rw [trace_smooth]
    exact globalTestFunctionBoundaryLinear_apply_ae m ⟨η,subset_univ _⟩
  have heq : ⟪trace m P,trace m V⟫_ℝ=⟪trace m Q,trace m V⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht,halfspace_Hilbert_trace_cutoff_ae χ P] with y hv hq
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hv]
    by_cases hz : η.toFun (joinTangentialNormal (y,0))=0
    · have hh : smoothBoundaryValue η.toFun y=0 := hz
      simp only [hh,zero_mul]
    · have hh : smoothBoundaryValue χ.toFun y=1 := hχ1 _ hz
      change trace m Q y=smoothBoundaryValue χ.toFun y*trace m P y at hq
      rw [hq,hh,one_mul]
  change |⟪trace m P,trace m V⟫_ℝ|≤_
  rw [heq]
  exact native_halfspace_trace_test_pair_abs_le Q η D hQ

theorem native_halfspace_reference_bulk_cancellation_boundary_bound {m : ℕ}
    (S T P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x≠0 →
      ∀ j,wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        wkpBaseCoordinateCLM (R j) x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x)
    (DP DR : ℝ) (hDP : 0≤DP) (hDR : 0≤DR)
    (hχ : ∀ x,|χ.toFun x|≤1) (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤DP)
    (hR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM (R i) x|≤DR) :
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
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
      DR*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue (squaredCutoff η).toFun y|)+
        2*DP*(∫ y : EuclideanSpace ℝ (Fin m),
          |smoothBoundaryValue (nativeCutoffDerivativeProduct η i).toFun y|) := by
  have hχ2 : ∀ x,(squaredCutoff η).toFun x≠0 → χ.toFun x=1 := by
    intro x hx
    apply hχ1 x
    intro hz
    apply hx
    change η.toFun x*η.toFun x=0
    rw [hz,zero_mul]
  have hχi : ∀ x,(nativeCutoffDerivativeProduct η i).toFun x≠0 → χ.toFun x=1 := by
    intro x hx
    apply hχ1 x
    intro hz
    apply hx
    change η.toFun x*PDE.partialDeriv i η.toFun x=0
    rw [hz,zero_mul]
  have hr := native_halfspace_trace_test_pair_abs_le_of_local_bulk_bound
    (R i) (squaredCutoff η) χ DR hDR hχ hχ2 hR
  have hp := native_halfspace_trace_test_pair_abs_le_of_local_bulk_bound
    P (nativeCutoffDerivativeProduct η i) χ DP hDP hχ hχi hP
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
