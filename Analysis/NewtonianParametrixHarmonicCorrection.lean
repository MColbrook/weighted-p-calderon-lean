module
public import NewtonianKernelMatrixCorrection
import Mathlib.Tactic

/-! Exact native source cancellation for the SAME Green column, actual
parametrix and constructed rough correction. The hypotheses are the literal
column/parametrix laws, discharged by the native and normal-model callers.
No harmonicity, smooth-reading, Fubini or correction-source certificate.
Codex AI; actual signed ordinary integral/native tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem newtonian_parametrix_corrected_reading_harmonic
    (hn : 1≤n) (S : Set E) (R : ℝ) (hR : 0≤R)
    (hBS : closedBall (0 : E) R⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (k : ℕ) (hk : k<n) (Cg Cf : ℝ) (hCg : 0≤Cg) (hCf : 0≤Cf)
    (hGPow : ∀ x∈closedBall (0 : E) R,∀ z∈closedBall (0 : E) R,x≠z →
      |G (x,z)|≤Cg/dist x z^k)
    (hColumns : ∀ z∈closedBall (0 : E) R,
      ∀ phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ),
        (∫ x,G (x,z)*scalarMatrixNegativeDivergence a phi x)=phi z)
    (q : E) (hq : q∈closedBall (0 : E) R) (F : E → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict (closedBall (0 : E) R)))
    (hFPow : ∀ z∈closedBall (0 : E) R,z≠q → |F z|≤Cf/dist z q^k)
    (P : E → ℝ)
    (hP : LocallyIntegrableOn P (ball (0 : E) R))
    (hGq : LocallyIntegrableOn (fun x => G (x,q)) (ball (0 : E) R))
    (hParametrix : ∀ phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ),
      (∫ x,P x*scalarMatrixNegativeDivergence a phi x)=
        phi q+∫ x,F x*phi x) :
    let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
    let V : E → ℝ := fun x => ∫ z in closedBall (0 : E) R,G (x,z)*F z
    let H : E → ℝ := fun x => G (x,q)-P x+V x
    LocallyIntegrableOn H (Ω : Set E) ∧
    ∀ phi : 𝓓(Ω,ℝ),
      Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
        (matrixTestOperator a ha Ω phi)=0 := by
  let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
  let μ : Measure E := volume.restrict (Ω : Set E)
  let V : E → ℝ := fun x => ∫ z in closedBall (0 : E) R,G (x,z)*F z
  let H : E → ℝ := fun x => G (x,q)-P x+V x
  obtain ⟨hFL,hVI,hVL,hVAct⟩ := newtonian_kernel_matrix_correction_native_source
    hn S R hR hBS G hG a ha k hk Cg Cf hCg hCf hGPow hColumns q hq F hF hFPow
  have hHL : LocallyIntegrableOn H (Ω : Set E) := (hGq.sub hP).add hVL
  have hGR : LocallyIntegrableOn (fun x => G (x,q)) (Ω : Set E) μ :=
    hGq.mono_measure Measure.restrict_le_self
  have hPR : LocallyIntegrableOn P (Ω : Set E) μ :=
    hP.mono_measure Measure.restrict_le_self
  have hVR : LocallyIntegrableOn V (Ω : Set E) μ :=
    hVL.mono_measure Measure.restrict_le_self
  have hFun : H=((fun x => G (x,q))+(-P))+V := by funext x; rfl
  have hDist : Distribution.ofFun Ω H μ ⊤=
      Distribution.ofFun Ω (fun x => G (x,q)) μ ⊤-
        Distribution.ofFun Ω P μ ⊤+Distribution.ofFun Ω V μ ⊤ := by
    rw [hFun,Distribution.ofFun_add (hGR.add hPR.neg) hVR,
      Distribution.ofFun_add hGR hPR.neg,Distribution.ofFun_neg]
    rfl
  refine ⟨hHL,?_⟩
  intro phi
  have hGreen : Distribution.ofFun Ω (fun x => G (x,q)) μ ⊤
      (matrixTestOperator a ha Ω phi)=phi q :=
    (ofFun_scalar_matrix_test_action Ω a ha (fun x => G (x,q)) hGq phi).trans
      (hColumns q hq phi)
  have hParam : Distribution.ofFun Ω P μ ⊤
      (matrixTestOperator a ha Ω phi)=phi q+Distribution.ofFun Ω F μ ⊤ phi := by
    rw [ofFun_scalar_matrix_test_action Ω a ha P hP phi]
    exact (hParametrix phi).trans
      (congrArg (fun t : ℝ => phi q+t)
        (native_ofFun_action_eq_global_integral Ω F hFL phi).symm)
  rw [hDist]
  change Distribution.ofFun Ω (fun x => G (x,q)) μ ⊤ (matrixTestOperator a ha Ω phi)-
      Distribution.ofFun Ω P μ ⊤ (matrixTestOperator a ha Ω phi)+
      Distribution.ofFun Ω V μ ⊤ (matrixTestOperator a ha Ω phi)=0
  rw [hGreen,hParam,hVAct phi]
  ring

end WeightedCalderon.DistributionRegularity
