module

public import NativeNormalStripEnergyBalance

/-! A genuine source vanishes in the compact pairing only on its true core.
Actual L2 representatives and the real test multiplier prove zero of
the localized pairing. No global zero-source extension, smooth load or
source derivative is assumed. Both original scalar-load terms in the
normal strip energy vanish on an actual zero-source Piola core.
Codex AI; attributed native L2/test support calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem native_cutoff_load_inner_zero_of_ae_core {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f X : DerivLp n 2 Ω)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hf : ∀ᵐ x ∂domainMeasure n Ω,χ.toFun x ≠ 0 → f x=0) :
    ⟪f,testFunctionLpTop (Ω := Ω) χ • X⟫_ℝ=0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf,testFunctionLpTop_apply_ae (Ω := Ω) χ,
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testFunctionLpTop (Ω := Ω) χ) X]
    with x hx hχ hm
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hm]
  simp only [Pi.smul_apply,smul_eq_mul]
  change testFunctionLpTop (Ω := Ω) χ x*X x*f x=0
  rw [hχ]
  by_cases hz : χ.toFun x=0
  · rw [hz,zero_mul,zero_mul]
  · rw [hx hz,mul_zero]

theorem native_normal_strip_scalar_source_terms_zero {m : ℕ}
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hf : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → f x=0) :
    ⟪f,testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ=0 ∧
    ⟪f,testFunctionLpTop (Ω := HalfSpace.upper (m+1))
      (nativeCutoffDerivativeProduct η (Fin.last m)) • wkpBaseCoordinateCLM T⟫_ℝ=0 := by
  constructor
  · apply native_cutoff_load_inner_zero_of_ae_core
    filter_upwards [hf] with x hx
    intro hη2
    apply hx
    intro hz
    apply hη2
    change η.toFun x*η.toFun x=0
    rw [hz,zero_mul]
  · apply native_cutoff_load_inner_zero_of_ae_core
    filter_upwards [hf] with x hx
    intro hηd
    apply hx
    intro hz
    apply hηd
    change η.toFun x*PDE.partialDeriv (Fin.last m) η.toFun x=0
    rw [hz,zero_mul]

end WeightedCalderon.CriticalRegularity
