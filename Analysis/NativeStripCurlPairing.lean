module

public import NormalStripPositionAlgebra
public import NativeReferenceCrossChain

/-! Genuine L2 pairing of the position curl on an actual cutoff core.
The two products are integrable from their true native L2 classes.
A displayed literal AE product identity is integrated only where the
real compact multiplier is nonzero; no altered global PDE is asserted.
This will consume the constructed native strip rows, not an energy bound.
Codex AI; attributed native L2/test graph calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_position_curl_cutoff_pairing {m : ℕ}
    (U V X Y R : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hpoint : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
      U x*X x-V x*Y x= -R x) :
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop χ
    let W := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩;
    ⟪U,q • X⟫_ℝ-⟪V,q • Y⟫_ℝ= -⟪R,wkpBaseCoordinateCLM W⟫_ℝ := by
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop χ
  let W := globalTestFunctionToUpperH1Linear m ⟨χ,subset_univ _⟩
  have hv : (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] χ.toFun := by
    simpa only [W,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
      baseIndex_toList,PDE.iteratedPartialDeriv] using
        halfspace_globalTest_coordinate_ae χ (baseIndex (m+1) 1)
  have hU := (Lp.memLp (q • X)).integrable_mul (Lp.memLp U)
  have hV := (Lp.memLp (q • Y)).integrable_mul (Lp.memLp V)
  dsimp only
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  change (∫ x,(q • X) x*U x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))-
    (∫ x,(q • Y) x*V x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))=
      -(∫ x,wkpBaseCoordinateCLM W x*R x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))
  change Integrable (fun x => (q • X) x*U x) _ at hU
  change Integrable (fun x => (q • Y) x*V x) _ at hV
  rw [← integral_sub hU hV,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hpoint,hv,testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) χ,
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) q X,
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) q Y] with x hx hvx hχ hX hY
  rw [hX,hY,hvx]
  simp only [Pi.smul_apply,smul_eq_mul]
  change q x*X x*U x-q x*Y x*V x= -(χ.toFun x*R x)
  change testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ x=_ at hχ
  rw [hχ]
  by_cases hz : χ.toFun x=0
  · simp only [hz,zero_mul,sub_self,neg_zero]
  · calc
      _=χ.toFun x*(U x*X x-V x*Y x) := by ring
      _=χ.toFun x*(-R x) := by rw [hx hz]
      _=_ := by ring

end WeightedCalderon.CriticalRegularity
