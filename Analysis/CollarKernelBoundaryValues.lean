module
public import CollarKernelWordRepresentation
public import H10BoundaryValues

/-! True zero-Dirichlet boundary values of the coherent-image kernel and
its first-variable derivative words. Each column is first realized as a
literal cutoff of an actual native H10 state; the proved continuous
H10 trace theorem then gives pointwise vanishing on the physical
frontier. Transpose reciprocity gives the other slot. No boundary-value
or Green-jet certificate is supplied.
New proof assembly: Codex AI. Reuses Palomar AI's
native H10 wrapper and the attributed actual trace/Morrey/Riesz proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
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
variable (D : SmoothBoundedDomain (m+1))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 theorem coherentImageKernelWord_column_H10
    (R : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (hR : ∀ F H : Y,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => ψ.toFun y*z.val y)
    (α : List (Fin (m+1))) (x : Space (m+1)) :
    ∃ U : H¹₀((D.carrier : Set (Space (m+1)))),baseRepresentative U.val
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,y) := by
  let L : Y →L[ℝ] Y := baseCoordCLM.comp R
  let v := closureEvaluationRiesz L (morreyOperatorWord hmor hconj A α) x
  let U := cutoffH10 D.carrier.isOpen ψ (R v)
  have he := (morreySourceBase_ae hmor hconj (by decide : 1 ≤ 0+1)
    (A 0) (readoutDenseMap L v)).trans (hA 0 (readoutDenseMap L v))
  have hc := cutoffCLM_base_apply_ae ψ (R v).val
  refine ⟨U,?_⟩
  filter_upwards [he,hc] with y hy hcy
  have hk : coherentImageKernelWord L A α [] (x,y) = ψ.toFun y*L v y :=
    (coherentImageKernelWord_transpose L hR A α [] x y).trans hy
  change baseRepresentative U.val y = ψ.toFun y*L v y at hcy
  exact hcy.trans hk.symm

 theorem coherentImageKernelWord_zero_on_right_boundary
    (R : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (hR : ∀ F H : Y,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => ψ.toFun y*z.val y)
    (α : List (Fin (m+1))) (x : Space (m+1))
    {y : Space (m+1)} (hy : y ∈ frontier (D.carrier : Set (Space (m+1)))) :
    coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,y) = 0 := by
  obtain ⟨U,hU⟩ := coherentImageKernelWord_column_H10 D R hR ψ A hA α x
  have hc : Continuous (fun t => coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,t)) := by
    have heq : (fun t => coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,t)) =
        (fun t => coherentImageKernelWord (baseCoordCLM.comp R) A [] α (t,x)) := by
      funext t
      exact coherentImageKernelWord_transpose (baseCoordCLM.comp R) hR A α [] x t
    rw [heq]
    change Continuous (fun t => morreyOperatorWord hmor hconj A [] t
      (readoutDenseMap (baseCoordCLM.comp R)
        (closureEvaluationRiesz (baseCoordCLM.comp R) (morreyOperatorWord hmor hconj A α) x)))
    exact (morreyOperatorWord_continuous hmor hconj A []).clm_apply continuous_const
  exact continuous_H10_representative_zero_on_boundary D U
    (fun t => coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,t)) hc.continuousOn hU hy

 theorem coherentImageKernelWord_zero_on_left_boundary
    (R : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (hR : ∀ F H : Y,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun y => ψ.toFun y*z.val y)
    (β : List (Fin (m+1))) {x : Space (m+1)}
    (hx : x ∈ frontier (D.carrier : Set (Space (m+1)))) (y : Space (m+1)) :
    coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) = 0 := by
  exact (coherentImageKernelWord_transpose (baseCoordCLM.comp R) hR A [] β x y).trans
    (coherentImageKernelWord_zero_on_right_boundary D R hR ψ A hA β y hx)

end WeightedCalderon.GreenSource
