module
public import CollarHomogeneousL2Energy
public import HilbertReadoutExtension

/-! Actual zero-trace H1 reconstruction of the closure of a homogeneous
family's L2 VALUE image. The proved boundary-valid energy estimate
controls the genuine cutoff graph by the SAME L2 value; dense extension
constructs the readout, its exact base and its actual homogeneous PDE.
No closedness, regularity or observation map for completion vectors is
assumed. This is a preparatory Riesz-image bridge, not a kernel theorem.
Mathlib dense extension and actual PDEAtlas graph/form facts are reused
through the attributed imports. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

 theorem exists_actual_homogeneous_L2_image_H10_readout
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hΩ : IsOpen Ω) (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (R : X →L[ℝ] H¹₀(Ω)) (V : Set (EuclideanSpace ℝ (Fin n)))
    (hR : ∀ z : X,∀ σ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ),
      tsupport σ.toFun ⊆ V → ∀ v : H¹₀(Ω),
      variableCoeffForm (multiplicationCoefficientOperator A) (R z)
        (cutoffH10 hΩ σ v) = 0)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hηV : tsupport η.toFun ⊆ V) :
    let L := baseCoordCLM.comp R
    ∃ J : (readoutRangeClosure L).toSubmodule →L[ℝ] H¹₀(Ω),
      (∀ z : X,J (readoutDenseMap L z) = cutoffH10 hΩ η (R z)) ∧
      (∀ z,baseCoordCLM (J z) = mulLpLeft (testFunctionLpTop (Ω := Ω) η) z.val) ∧
      ∀ (W : Set (EuclideanSpace ℝ (Fin n))),IsOpen W →
        EqOn η.toFun (fun _ => 1) W →
        ∀ z,∀ σ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ),
          tsupport σ.toFun ⊆ W → ∀ v : H¹₀(Ω),
          variableCoeffForm (multiplicationCoefficientOperator A) (J z)
            (cutoffH10 hΩ σ v) = 0 := by
  let L : X →L[ℝ] DerivLp n 2 Ω := baseCoordCLM.comp R
  let Q : X →L[ℝ] H¹₀(Ω) := (cutoffH10 hΩ η).comp R
  obtain ⟨C,hC,hbound⟩ := actual_homogeneous_H10_cutoff_L2_bound hΩ A hA η
  have hQ (z : X) : ‖Q z‖ ≤ C*‖L z‖ :=
    hbound (R z) (hR z (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hηV) (R z))
  let J := extendReadout L Q.toLinearMap
  have hJ (z : X) : J (readoutDenseMap L z) = cutoffH10 hΩ η (R z) :=
    extendReadout_apply L Q.toLinearMap C hQ z
  refine ⟨J,hJ,?_,?_⟩
  · intro z
    refine (readoutDenseMap_denseRange L).induction ?_ ?_ z
    · rintro _ ⟨w,rfl⟩
      rw [hJ,baseCoordCLM_cutoffH10]
      rfl
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro W hW hηone z σ hσ v
    refine (readoutDenseMap_denseRange L).induction ?_ ?_ z
    · rintro _ ⟨w,rfl⟩
      rw [hJ]
      exact (native_cutoff_form_agrees_on_plateau hΩ A η σ W hW hηone hσ (R w) v).trans
        (hR w σ (hσ.trans (fun x hx =>
          hηV (subset_tsupport η.toFun (by change η.toFun x ≠ 0;rw [hηone hx];exact one_ne_zero)))) v)
    · exact isClosed_eq (by fun_prop) (by fun_prop)

end WeightedCalderon.GreenSource
