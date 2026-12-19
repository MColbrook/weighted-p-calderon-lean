module
public import CollarRieszKernel
public import CollarL2ImageMorrey

/-! A true joint boundary-approaching kernel is CONSTRUCTED for an actual
symmetric L2-to-H10 family satisfying the literal homogeneous smooth-SPD
collar equation. Actual relative-L2 energy, dense H10 reconstruction,
all-order boundary regularity and the genuine Sobolev ladder construct
every image-space graph used by Riesz; none is a desired input. The
localized kernel represents the original symmetric operator. Both
variables lie within the physical closure, with no separated-interior
pole assumption and no ambient-neighborhood smooth-extension claim.
Imported proofs retain their attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem actual_symmetric_homogeneous_collar_exists_joint_kernel
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (hsym : ∀ F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      ⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun ⊆ V → ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
        (cutoffH10 D.carrier.isOpen σ v) = 0)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W) :
    let L := baseCoordCLM.comp R
    ∃ (e : Space (m+1) → (readoutRangeClosure L).toSubmodule →L[ℝ] ℝ)
      (K : Space (m+1) × Space (m+1) → ℝ),
      ContDiffOn ℝ ∞ e (closure (D.carrier : Set (Space (m+1)))) ∧
      ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
        closure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y) = K (y,x)) ∧
      (∀ z,(fun y => e y z) =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => ψ.toFun y*z.val y) ∧
      (∀ x,(fun y => K (x,y)) =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => ψ.toFun y*L (closureEvaluationRiesz L e x) y) ∧
      ∀ (x : Space (m+1)) (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))),
        Integrable (fun y => F y*K (x,y)) (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) =
          e x (readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
  letI : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
    apply ENNReal.one_le_ofReal.mpr
    exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
  let L : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := baseCoordCLM.comp R
  have hex (k : ℕ) := actual_homogeneous_L2_image_supercritical_operators
    D G hG R V hR η hηV W hW hηone k ψ hψ
  let A (k : ℕ) := (hex k).choose
  have hA (k : ℕ) (z : (readoutRangeClosure L).toSubmodule) :
      baseRepresentative (A k z)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun y => ψ.toFun y*z.val y := by
    have hb := (hex k).choose_spec.1 z
    filter_upwards [hb,mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) z.val,
      testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) ψ] with y hy hm hψy
    exact hy.trans (hm.trans (congrArg (fun t : ℝ => t*z.val y) hψy))
  exact actual_coherent_image_exists_joint_collar_kernel D.carrier.isOpen L hsym ψ A hA

end WeightedCalderon.GreenSource
