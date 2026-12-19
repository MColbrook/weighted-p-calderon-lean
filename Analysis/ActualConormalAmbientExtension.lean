module
public import BoundaryKernelAmbientExtension
public import HomogeneousCollarKernelJets

/-! ONE actual compact ambient smooth extension of the localized
physical mixed conormal kernel. Actual chart-face geometry and the
proved within-closure mixed field give the extension. The homogeneous
collar version CONSTRUCTS every coherent Sobolev/Morrey image operator
from the literal native PDE before choosing charts or cutoffs; no
regularity, image, kernel or jet certificate is an input. Both actual
weighted exponent-range inverse differences can instantiate it.
Identification with the physical DN difference still requires the
separate actual Gauss--Green passages and is not asserted here.
New proof assembly: Codex AI. Attributed real
boundary bootstrap, Riesz/Morrey, normals and chart geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
variable (D : SmoothBoundedDomain (m+1))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))

 theorem coherentImageConormalKernel_exists_compact_ambient_extension
    (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] baseRepresentative (A k z))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (i j : Fin (m+1))
    (heside : ∀ x ∈ e.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < e x i)
    (hfside : ∀ x ∈ f.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < f x j)
    (χ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχ : tsupport χ.toFun ⊆ actualBoundaryFaceWindow e i)
    (hρ : tsupport ρ.toFun ⊆ actualBoundaryFaceWindow f j) :
    ∃ H : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ x ∈ frontier (D.carrier : Set (Space (m+1))) ∩ e.source,
        ∀ y ∈ frontier (D.carrier : Set (Space (m+1))) ∩ f.source,
          H (x,y)=χ x*ρ y*coherentImageConormalKernel L A G e f i j (x,y) :=
  actualBoundaryKernel_exists_compact_smooth_extension (D.carrier : Set (Space (m+1)))
    e f he hei hf hfi i j heside hfside (coherentImageConormalKernel L A G e f i j)
    (coherentImageConormalKernel_contDiffOn D.carrier.isOpen L A hA G hG e f he hei hf hfi i j)
    χ ρ hχ hρ

 theorem actual_homogeneous_collar_exists_ambient_conormal_extension
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (R : Y →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z)
        (cutoffH10 D.carrier.isOpen ρ v)=0)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηV : tsupport η.toFun ⊆ V)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W) :
    ∃ A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))),
      (∀ j z,baseRepresentative (A j z)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun y => ψ.toFun y*z.val y) ∧
      ∀ (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
        ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm → ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm →
        ∀ i j,
        (∀ x ∈ e.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < e x i) →
        (∀ x ∈ f.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0 < f x j) →
        ∀ χ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
        tsupport χ.toFun ⊆ actualBoundaryFaceWindow e i → tsupport ρ.toFun ⊆ actualBoundaryFaceWindow f j →
        ∃ H : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
          ∀ x ∈ frontier (D.carrier : Set (Space (m+1))) ∩ e.source,
            ∀ y ∈ frontier (D.carrier : Set (Space (m+1))) ∩ f.source,
              H (x,y)=χ x*ρ y*coherentImageConormalKernel (baseCoordCLM.comp R) A G e f i j (x,y) := by
  obtain ⟨A,hA⟩ := actual_homogeneous_collar_exists_coherent_Morrey_image D G hG R V hR η hηV W hW hηone ψ hψ
  refine ⟨A,hA,?_⟩
  intro e f he hei hf hfi i j heside hfside χ ρ hχ hρ
  exact coherentImageConormalKernel_exists_compact_ambient_extension D (baseCoordCLM.comp R) A
    (fun j k z => (hA j z).trans (hA k z).symm) G hG e f he hei hf hfi i j heside hfside χ ρ hχ hρ

end WeightedCalderon.GreenSource
