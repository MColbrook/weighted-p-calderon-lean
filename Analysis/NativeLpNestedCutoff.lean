module
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates

/-! True nested real smooth cutoffs fix the native L2 input class.
No pointwise representative convention is assumed; the actual Lp
multiplication identities are reused from pinned PDEAtlas. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem nativeLp_nested_cutoff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (χ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hχ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x = 1) (F : DerivLp n 2 Ω) :
    mulLpLeft (testFunctionLpTop (Ω := Ω) χ)
      (mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F) =
        mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F := by
  have he : TestFunction.mul χ ψ = ψ := by
    ext x
    change χ.toFun x*ψ.toFun x = ψ.toFun x
    by_cases hx : x ∈ tsupport ψ.toFun
    · rw [hχ x hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  change testFunctionLpTop (Ω := Ω) χ •
    (testFunctionLpTop (Ω := Ω) ψ • F) = testFunctionLpTop (Ω := Ω) ψ • F
  rw [lpSMul_top_top_two_assoc,← testFunctionLpTop_mul,he]

end WeightedCalderon.GreenSource
