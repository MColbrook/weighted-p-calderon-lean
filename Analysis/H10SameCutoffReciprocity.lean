module
public import MatrixSameCutoffSymmetry

/-! True same-real-cutoff reciprocity for a genuinely symmetric native
L2-to-H10 source map. The actual source's value symmetry is the explicit
algebraic premise of this generic helper, and is proved for the canonical
singular source in its application. No PDE/kernel estimate is assumed.
Native product pairing is reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem native_H10_source_same_cutoff_reciprocity
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (S : DerivLp n 2 Ω →L[ℝ] H¹₀(Ω))
    (hsym : ∀ F H : DerivLp n 2 Ω,⟪baseCoordCLM (S F),H⟫_ℝ = ⟪F,baseCoordCLM (S H)⟫_ℝ)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (F H : DerivLp n 2 Ω) :
    let Mχ : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω := mulLpLeft (testFunctionLpTop χ)
    ⟪baseCoordCLM (cutoffH10 hΩ χ (S (Mχ F))),H⟫_ℝ =
      ⟪F,baseCoordCLM (cutoffH10 hΩ χ (S (Mχ H)))⟫_ℝ := by
  dsimp only
  rw [baseCoordCLM_cutoffH10,baseCoordCLM_cutoffH10]
  change ⟪testFunctionLpTop (Ω := Ω) χ •
      baseCoordCLM (S (testFunctionLpTop (Ω := Ω) χ • F)),H⟫_ℝ = _
  rw [Lp.inner_lpSMul_left,hsym,Lp.inner_lpSMul_left]
  rfl

end WeightedCalderon.GreenSource
