module
public import MatrixCollarSobolevOperator
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-! True same-real-cutoff symmetry of the actual unshifted matrix
Dirichlet inverse. The smooth SPD tensor's native symmetry is derived
from its actual coefficient representatives and positive definiteness;
no symmetry certificate is added. Reused native Lp product pairing and
variational uniqueness retain attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

 theorem smoothTensor_native_matrix_symmetric {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G) :
    AESymmetricCoefficient (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) := by
  intro i j
  filter_upwards [globalSmoothTensorGraph_base_ae D G hG 1 i j,
    globalSmoothTensorGraph_base_ae D G hG 1 j i] with x hij hji
  change wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j) x =
    wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 j i) x
  change wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 i j) x = G x i j at hij
  change wkpBaseCoordinateCLM (globalSmoothTensorGraph D G hG 1 j i) x = G x j i at hji
  rw [hij,hji]
  have hs := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j)
    (hG.2 x (mem_univ x)).1
  simpa only [Matrix.conjTranspose_apply,star_trivial] using hs.symm

 theorem matrixDirichletSource_same_cutoff_reciprocity
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (hSym : AESymmetricCoefficient A)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (F H : DerivLp n 2 Ω) :
    let S := matrixDirichletSource hn hΩb A hA
    let Mχ : DerivLp n 2 Ω →L[ℝ] DerivLp n 2 Ω := mulLpLeft (testFunctionLpTop χ)
    ⟪baseCoordCLM (cutoffH10 hΩ χ (S (Mχ F))),H⟫_ℝ =
      ⟪F,baseCoordCLM (cutoffH10 hΩ χ (S (Mχ H)))⟫_ℝ := by
  dsimp only
  rw [baseCoordCLM_cutoffH10,baseCoordCLM_cutoffH10]
  change ⟪testFunctionLpTop (Ω := Ω) χ •
      baseCoordCLM (matrixDirichletSource hn hΩb A hA
        (testFunctionLpTop (Ω := Ω) χ • F)),H⟫_ℝ = _
  rw [Lp.inner_lpSMul_left]
  rw [matrixDirichletSource_value_symmetry hn hΩb A hA hSym]
  rw [Lp.inner_lpSMul_left]
  rfl

end WeightedCalderon.GreenSource
