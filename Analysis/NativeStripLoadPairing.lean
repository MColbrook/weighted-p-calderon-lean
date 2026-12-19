module

public import NativeStripCurlPairing

/-! Literal integrated position-load decomposition on the true normal strip.
The source full-normal load is its actual native definition. Its reference
position rows are constructed from the datum Hessian rows and spatial
chain load. Genuine weak strip/curl rows imply the integrated identity;
they are not replaced by an assumed energy estimate or a modified PDE.
Both inactive sets are retained. Actual source strip constructors discharge
these displayed coordinate rows downstream.
Codex AI; attributed native finite/L2 strip calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem native_full_normal_strip_load_pairing {m : ℕ}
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
            nativeFullReferencePositionRow B H GS (Fin.last m) i (Fin.last m) x else 0) :
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
    (∑ i,⟪nativeFullNormalLoad B H f GQ GS (Fin.last m) i,
      q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)=
      (∑ i,⟪GQ i (Fin.last m),q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)+
        ⟪f,q • wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
        ∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i)-
          wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)),
          wkpBaseCoordinateCLM V2⟫_ℝ := by
  classical
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop (squaredCutoff η)
  let U := nativeFullReferencePositionRow B H GS (Fin.last m)
  let DT := fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) T
  let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
  have hpair (i : Fin (m+1)) :
      ⟪U i i,q • DT (Fin.last m)⟫_ℝ-⟪U i (Fin.last m),q • DT i⟫_ℝ=
        -⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i)-
          wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)),
          wkpBaseCoordinateCLM V2⟫_ℝ := by
    apply native_halfspace_position_curl_cutoff_pairing
    filter_upwards [hDT,hCurl,
      Lp.coeFn_sub
        (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i))
        (wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)))] with x hd hc hs
    intro hη2
    have hη : η.toFun x ≠ 0 := by
      intro hz
      apply hη2
      change η.toFun x*η.toFun x=0
      rw [hz,zero_mul]
    have ht := hd hη
    have hr := hc hη i
    dsimp only [DT,U]
    rw [hs]
    simp only [Pi.sub_apply]
    rw [ht (Fin.last m),ht i,hr]
    split_ifs <;> ring
  have hrow (i : Fin (m+1)) :
      ⟪nativeFullNormalLoad B H f GQ GS (Fin.last m) i,q • DT i⟫_ℝ=
        (if i=Fin.last m then ⟪f+∑ l,U l l,q • DT i⟫_ℝ else 0)+
          ⟪GQ i (Fin.last m),q • DT i⟫_ℝ-⟪U i (Fin.last m),q • DT i⟫_ℝ := by
    rw [nativeFullNormalLoad_eq_reference_position_rows]
    by_cases hi : i=Fin.last m <;>
      simp only [hi,ite_true,ite_false,inner_add_left,inner_sub_left,inner_zero_left,zero_add,U]
  dsimp only
  change (∑ i,⟪nativeFullNormalLoad B H f GQ GS (Fin.last m) i,q • DT i⟫_ℝ)=_
  simp only [hrow,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true,inner_add_left,sum_inner]
  have hp : (∑ i,⟪U i i,q • DT (Fin.last m)⟫_ℝ)-
      (∑ i,⟪U i (Fin.last m),q • DT i⟫_ℝ)=
      -(∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i i)-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (R i (Fin.last m)),
        wkpBaseCoordinateCLM V2⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    simp only [hpair,Finset.sum_neg_distrib]
  linarith only [hp]

end WeightedCalderon.CriticalRegularity
