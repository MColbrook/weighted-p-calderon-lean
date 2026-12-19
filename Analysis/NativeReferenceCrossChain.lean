module

public import NativePotentialCutoffCross

/-! Exact reference cross term from genuine native primitive chain rows.
A literal AE chain identity on the ACTUAL cutoff support is used, never a
supplied energy estimate or an altered all-test PDE. Native L2 products,
actual compact test graphs and completed Green then derive the cross
formula. Its boundary potential is RETAINED with the correct sign.
The source chain/level/cutoff construction must supply the displayed rows;
this generic lemma does not assume them in a final source theorem.
Reuse attributed actual native primitive/compact graph/Green calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_primitive_chain_test_pairing {m : ℕ}
    (S T P R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (j : Fin (m+1))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x≠0 →
      wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        wkpBaseCoordinateCLM R x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x) :
    let V := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩
    ⟪wkpBaseCoordinateCLM S,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
        wkpCoordinateCLM (singleDerivIndex (m+1) j) T⟫_ℝ=
      ⟪wkpBaseCoordinateCLM R-wkpCoordinateCLM (singleDerivIndex (m+1) j) P,
        wkpBaseCoordinateCLM V⟫_ℝ := by
  let V := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩
  have hv : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin (m+1))→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] χ.toFun := by
    simpa only [V,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
      baseIndex_toList,PDE.iteratedPartialDeriv] using
        halfspace_globalTest_coordinate_ae χ (baseIndex (m+1) 1)
  dsimp only
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hchain,hv,testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) χ,
    Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ)
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) T),
    Lp.coeFn_sub (wkpBaseCoordinateCLM R)
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) P)] with x hc hvx hχ hm hs
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hm,hs,hvx]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply]
  rw [hχ]
  by_cases hz : χ.toFun x=0
  · simp only [hz,zero_mul,mul_zero]
  · have hh := hc hz
    calc
      χ.toFun x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x*wkpBaseCoordinateCLM S x=
          χ.toFun x*(wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x) := by ring
      _=χ.toFun x*(wkpBaseCoordinateCLM R x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x) := by rw [hh]

theorem native_halfspace_reference_cutoff_cross_of_primitive_chain {m : ℕ}
    (S T P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x≠0 →
      ∀ j,wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        wkpBaseCoordinateCLM (R j) x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x) :
    let χi := nativeCutoffDerivativeProduct η i
    let χn := nativeCutoffDerivativeProduct η (Fin.last m)
    let Vi := globalTestFunctionToUpperH1Linear m ⟨χi,subset_univ _⟩
    let Vn := globalTestFunctionToUpperH1Linear m ⟨χn,subset_univ _⟩
    ⟪wkpBaseCoordinateCLM S,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χi •
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
      ⟪wkpBaseCoordinateCLM S,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χn •
          wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ=
      ⟪wkpBaseCoordinateCLM (R (Fin.last m)),wkpBaseCoordinateCLM Vi⟫_ℝ-
        ⟪wkpBaseCoordinateCLM (R i),wkpBaseCoordinateCLM Vn⟫_ℝ+
        ⟪trace m P,trace m Vi⟫_ℝ := by
  have hχ (j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      (nativeCutoffDerivativeProduct η j).toFun x≠0 →
      ∀ l,wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) l) T x=
        wkpBaseCoordinateCLM (R l) x-wkpCoordinateCLM (singleDerivIndex (m+1) l) P x := by
    filter_upwards [hchain] with x hx
    intro hne
    apply hx
    intro hzero
    apply hne
    change η.toFun x*PDE.partialDeriv j η.toFun x=0
    rw [hzero,zero_mul]
  have h1 := native_halfspace_primitive_chain_test_pairing S T P (R (Fin.last m))
    (Fin.last m) (nativeCutoffDerivativeProduct η i)
      (by filter_upwards [hχ i] with x hx;exact fun h => hx h (Fin.last m))
  have h2 := native_halfspace_primitive_chain_test_pairing S T P (R i)
    i (nativeCutoffDerivativeProduct η (Fin.last m))
      (by filter_upwards [hχ (Fin.last m)] with x hx;exact fun h => hx h i)
  have hgreen := native_halfspace_potential_cutoff_cross_green P η i hi
  dsimp only at h1 h2 hgreen ⊢
  rw [h1,h2,inner_sub_left,inner_sub_left]
  linarith only [hgreen]

end WeightedCalderon.CriticalRegularity
