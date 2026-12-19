module
public import MatrixBoundaryLoadConormal
public import HomogeneousCollarKernelJets
public import CollarKernelClassicalExtension
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates

/-! Genuine homogeneous weak equations and physical conormal load readings
for the actual coherent inverse-difference kernel columns, including
parameters on the physical boundary. A column is the real cutoff of R
applied to its actual Riesz source. The plateau form identity proves its
compact-test PDE; finite-order ambient extension plus the actual native
load/Gauss--Green theorem then gives the true surface integral. No column
PDE, boundary continuity, jet or conormal certificate is introduced.
New assembly Codex AI; attributed true native
cutoff products, Morrey/Riesz image and finite-order extension proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)

 theorem native_cutoff_homogeneous_on_actual_plateau
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (u : H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hu : ∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
        variableCoeffForm (multiplicationCoefficientOperator A) u (cutoffH10 D.carrier.isOpen ρ v)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N ⊆ V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (probe : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1)))) (hprobe : tsupport probe.1.toFun ⊆ N) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator A)
      (cutoffH10 D.carrier.isOpen ψ u).val (testFunctionToH10 probe)=0 := by
  obtain ⟨χ,O,hχ,hχc,hχN,hO,hprobeO,_hON,hχone,_hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact (tsupport probe.1.toFun) N probe.1.hasCompactSupport hN hprobe
  let ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
  have hfix : cutoffH10 D.carrier.isOpen ρ (testFunctionToH10 probe)=testFunctionToH10 probe := by
    apply cutoffH10_eq_self_of_base_ae
    filter_upwards [baseCoordCLM_testFunction_apply_ae probe] with x hx
    rw [hx]
    by_cases hz : probe.1.toFun x=0
    · simp only [hz,mul_zero]
    · rw [show ρ.toFun x=1 from hχone (hprobeO (subset_tsupport probe.1.toFun hz)),one_mul]
  change variableCoeffForm (multiplicationCoefficientOperator A)
    (cutoffH10 D.carrier.isOpen ψ u) (testFunctionToH10 probe)=0
  rw [← hfix]
  exact (native_cutoff_form_agrees_on_plateau D.carrier.isOpen A ψ ρ N hN hψone hχN u
    (testFunctionToH10 probe)).trans (hu ρ (hχN.trans hNV) (testFunctionToH10 probe))

 theorem coherentImageKernelWord_column_actual_native_equation
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z) (cutoffH10 D.carrier.isOpen ρ v)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N ⊆ V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => ψ.toFun x*z.val x)
    (β : List (Fin (m+1))) (y : Space (m+1)) :
    ∃ U : H¹₀((D.carrier : Set (Space (m+1)))),
      (baseRepresentative U.val
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y)) ∧
      ∀ probe : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))),tsupport probe.1.toFun ⊆ N →
        interiorVariableCoeffForm (multiplicationCoefficientOperator
          (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) U.val (testFunctionToH10 probe)=0 := by
  let L := baseCoordCLM.comp R
  let v := closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β) y
  let U := cutoffH10 D.carrier.isOpen ψ (R v)
  have he := (morreySourceBase_ae hmor hconj (by decide : 1≤0+1)
    (A 0) (readoutDenseMap L v)).trans (hA 0 (readoutDenseMap L v))
  have hc := cutoffCLM_base_apply_ae ψ (R v).val
  refine ⟨U,?_,?_⟩
  · filter_upwards [he,hc] with x hx hcx
    exact hcx.trans hx.symm
  · intro probe hprobe
    exact native_cutoff_homogeneous_on_actual_plateau D _ (R v) V (hR v) ψ N hN hNV hψone probe hprobe

 theorem coherentImageKernelWord_column_actual_conormal_load
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z) (cutoffH10 D.carrier.isOpen ρ v)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N ⊆ V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => ψ.toFun x*z.val x)
    (β : List (Fin (m+1))) (y : Space (m+1)) :
    letI := D.geometricAtlas
    ∃ g : Space (m+1) → ℝ,ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      EqOn g (fun x => coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y))
        (closure (D.carrier : Set (Space (m+1)))) ∧
      ∀ φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport φ.toFun ⊆ N →
        Integrable (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x)
          (domainMeasure D.carrier) ∧
        Integrable (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux G g) x)
          (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
        (∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x
          ∂domainMeasure D.carrier)=
          ∫ x,φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
            (classicalSmoothMatrixFlux G g) x
            ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  obtain ⟨U,hU,hweak⟩ := coherentImageKernelWord_column_actual_native_equation
    D G hG R V hR ψ N hN hNV hψone A hA β y
  have hcoh j k z := (hA j z).trans (hA k z).symm
  obtain ⟨g,hg,hgc,hgK⟩ := actual_kernel_column_exists_finite_ambient_extension
    D (baseCoordCLM.comp R) A hcoh β y 1
  have hUg : (wkpBaseCoordinateCLM U.val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g := by
    filter_upwards [hU,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    exact hx.trans (hgK (subset_closure hxD)).symm
  exact ⟨g,hg,hgc,hgK,fun φ hφ => matrixBoundaryLoad_eq_actual_conormal D G hG N hN U g hg hUg hweak φ hφ⟩

end WeightedCalderon.GreenSource
