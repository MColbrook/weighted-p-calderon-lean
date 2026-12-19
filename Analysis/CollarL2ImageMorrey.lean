module
public import CollarL2ImageSobolev
public import SupercriticalSobolevLift

/-! Genuine bounded supercritical Sobolev maps on the closure of an
actual homogeneous family's L2 VALUE image. Actual all-order boundary
membership is already proved by reconstruction/PDE, and the real bounded
domain Sobolev ladder supplies the exponent gain. No Morrey/point/kernel
certificate is supplied. PDEAtlas Sobolev and injective Banach lift
proofs are reused through attributed imports. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩

 theorem actual_homogeneous_L2_image_supercritical_operators
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (R : X →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hR : ∀ z : X,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun ⊆ V → ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
        (cutoffH10 D.carrier.isOpen σ v) = 0)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W) :
    let L := baseCoordCLM.comp R
    ∀ (k : ℕ) (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport ψ.toFun ⊆ W →
      ∃ A : (readoutRangeClosure L).toSubmodule →L[ℝ]
          W^{k+1,ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))}((D.carrier : Set (Space (m+1)))),
        (∀ z,baseRepresentative (A z)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) z.val :
              Space (m+1) → ℝ)) ∧
        ∃ B : ℝ,0 < B ∧ ∀ z,‖A z‖ ≤ B*‖z‖ := by
  dsimp only
  intro k ψ hψ
  let L : X →L[ℝ] DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := baseCoordCLM.comp R
  let B0 : (readoutRangeClosure L).toSubmodule →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)).comp
      (readoutRangeClosure L).toSubmodule.subtypeL
  obtain ⟨atlas,_hchart,_hinv⟩ :=
    (source_domain_all_order_graph_boundary D 2).exists_higherOrderBoundaryAtlas
      0 D.carrier.isOpen D.bounded
  exact SobolevLift.exists_supercritical_sobolev_source_operator D.carrier.isOpen atlas k B0
    (fun z => by
      obtain ⟨A,hA,hbound⟩ := actual_homogeneous_L2_image_all_order_operators
        D G hG R V hR η hηV W hW hηone (k+(m+1)+1) ψ hψ
      exact ⟨A z,hA z⟩)

end WeightedCalderon.GreenSource
