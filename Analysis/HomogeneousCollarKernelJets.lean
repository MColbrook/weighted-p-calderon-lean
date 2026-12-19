module
public import CollarKernelBoundaryValues
public import CollarConormalKernelField
public import CollarL2ImageMorrey

/-! The actual homogeneous-collar PDE constructs the coherent Morrey
image operators and hence ONE derivative kernel family, its actual L2
integral representation, zero boundary values and smooth physical
conormal field. Every Sobolev image/jet object is an OUTPUT of actual
energy, boundary bootstrap and dense-image reconstruction. This is a
generic literal PDE interface, instantiated by the canonical weighted
and SPD inverse differences in separate downstream leaves; no DN
variational identity is claimed by this analytic factory.
New proof assembly: Codex AI. Attributed actual
PDEAtlas boundary regularity and earlier AI image/Riesz proofs reused. -/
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
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
variable (D : SmoothBoundedDomain (m+1))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

variable (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
variable (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  H¹₀((D.carrier : Set (Space (m+1)))))
variable (V : Set (Space (m+1)))
variable (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
  tsupport ρ.toFun ⊆ V → ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
  variableCoeffForm (multiplicationCoefficientOperator
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
    (cutoffH10 D.carrier.isOpen ρ v) = 0)
variable (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
variable (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
variable (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W)

 include G hG V hR η hηV W hW hηone hψ in
 theorem actual_homogeneous_collar_exists_coherent_Morrey_image :
    ∃ A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))),
      ∀ j z,baseRepresentative (A j z)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun y => ψ.toFun y*z.val y := by
  let L : Y →L[ℝ] Y := baseCoordCLM.comp R
  have hex (k : ℕ) := actual_homogeneous_L2_image_supercritical_operators
    D G hG R V hR η hηV W hW hηone k ψ hψ
  let A (k : ℕ) := (hex k).choose
  refine ⟨A,?_⟩
  intro k z
  have hb := (hex k).choose_spec.1 z
  filter_upwards [hb,mulLpLeft_apply_ae
    (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) z.val,
    testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) ψ] with y hy hm hψy
  exact hy.trans (hm.trans (congrArg (fun t : ℝ => t*z.val y) hψy))

 include G hG V hR η hηV W hW hηone hψ in
 theorem actual_homogeneous_collar_exists_kernel_word_family
    (hsym : ∀ F H : Y,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ) :
    ∃ A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))),
      (∀ j z,baseRepresentative (A j z)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun y => ψ.toFun y*z.val y) ∧
      (∀ α β,ContDiffOn ℝ ∞ (coherentImageKernelWord (baseCoordCLM.comp R) A α β)
        (closure (D.carrier : Set (Space (m+1))) ×ˢ closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ α β x y,coherentImageKernelWord (baseCoordCLM.comp R) A α β (x,y) =
        coherentImageKernelWord (baseCoordCLM.comp R) A β α (y,x)) ∧
      (∀ α β y x,x ∈ closure (D.carrier : Set (Space (m+1))) →
        HasFDerivWithinAt (fun t => coherentImageKernelWord (baseCoordCLM.comp R) A α β (t,y))
          (coherentImageKernelWordDerivativeX (baseCoordCLM.comp R) A α β (x,y))
          (closure (D.carrier : Set (Space (m+1)))) x) ∧
      (∀ F : Y,(∀ x,Integrable
        (fun y => F y*coherentImageKernelWord (baseCoordCLM.comp R) A [] [] (x,y))
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
        (fun x => ∫ y,F y*coherentImageKernelWord (baseCoordCLM.comp R) A [] [] (x,y)
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
            fun x => ψ.toFun x*baseCoordCLM
              (R (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x) ∧
      (∀ α x y,y ∈ frontier (D.carrier : Set (Space (m+1))) →
        coherentImageKernelWord (baseCoordCLM.comp R) A α [] (x,y) = 0) ∧
      ∀ (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
        ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm →
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm → ∀ k l,
        ContDiffOn ℝ ∞ (coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l)
          ((closure (D.carrier : Set (Space (m+1))) ∩ e.source) ×ˢ
            (closure (D.carrier : Set (Space (m+1))) ∩ f.source)) := by
  obtain ⟨A,hA⟩ := actual_homogeneous_collar_exists_coherent_Morrey_image
    D G hG R V hR η hηV W hW hηone ψ hψ
  have hcoh j k z := (hA j z).trans (hA k z).symm
  refine ⟨A,hA,?_,?_,?_,?_,?_,?_⟩
  · intro α β
    exact coherentImageKernelWord_contDiffOn_closure D.carrier.isOpen (baseCoordCLM.comp R) A hcoh α β
  · intro α β x y
    exact coherentImageKernelWord_transpose (baseCoordCLM.comp R) hsym A α β x y
  · intro α β y x hx
    exact coherentImageKernelWord_hasFDerivWithinAt_left D.carrier.isOpen (baseCoordCLM.comp R) A hcoh α β y hx
  · intro F
    exact ⟨fun x => (coherentImageKernelWord_zero_integral (baseCoordCLM.comp R) hsym ψ A hA x F).1,
      coherentImageKernelWord_zero_represents_original (baseCoordCLM.comp R) hsym ψ A hA F⟩
  · intro α x y hy
    exact coherentImageKernelWord_zero_on_right_boundary D R hsym ψ A hA α x hy
  · intro e f he hei hf hfi k l
    exact coherentImageConormalKernel_contDiffOn D.carrier.isOpen (baseCoordCLM.comp R) A hcoh
      G hG e f he hei hf hfi k l

end WeightedCalderon.GreenSource
