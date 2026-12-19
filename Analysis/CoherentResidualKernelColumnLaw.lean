module
public import CollarKernelColumnEquation
public import NativeMatrixTestPairing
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

 theorem coherentImageKernelWord_column_matrix_integral_zero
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
    (β : List (Fin (m+1))) (y : Space (m+1))
    (φ : SmoothTest D.carrier)
    (hφ : tsupport (φ : Space (m+1)→ℝ)⊆N) :
    Integrable
      (fun x => coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) *
        (-CalderonN.Elliptic.Lop (fun i j x => G x i j) φ x))
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
    (∫ x,coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) *
        (-CalderonN.Elliptic.Lop (fun i j x => G x i j) φ x)
      ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0 := by
  obtain ⟨U,hU,hWeak⟩ := coherentImageKernelWord_column_actual_native_equation
    D G hG R V hR ψ N hN hNV hψone A hA β y
  let a := fun i j x => G x i j
  let ha := fun i j => contDiffOn_univ.mp (hG.1 i j)
  let B := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  have hs : ∀ i j x,a i j x=a j i x := by
    intro i j x
    simpa only [a,star_trivial] using (hG.2 x (mem_univ x)).isHermitian.apply j i
  have hi := WeightedCalderon.DistributionRegularity.nativeH1_matrixTest_integral
    D.carrier B a ha hs
      (fun i j => globalSmoothTensorGraph_base_ae D G hG 1 i j) U.val φ
  let probe : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))) :=
    ⟨WeightedCalderon.DistributionRegularity.globalizeNativeTest φ,φ.tsupport_subset⟩
  have hzero :
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U.val
        (WeightedCalderon.DistributionRegularity.nativeTestH10 D.carrier φ)=0 := by
    exact hWeak probe hφ
  change (wkpBaseCoordinateCLM U.val : Space (m+1)→ℝ)
    =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      fun x => coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) at hU
  have he :
      (fun x => wkpBaseCoordinateCLM U.val x *
        WeightedCalderon.DistributionRegularity.matrixTestOperator a ha D.carrier φ x)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
      fun x => coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) *
        (-CalderonN.Elliptic.Lop (fun i j x => G x i j) φ x) := by
    filter_upwards [hU] with x hx
    rw [hx]
    rfl
  exact ⟨hi.1.congr he,(integral_congr_ae he).symm.trans (hi.2.trans hzero)⟩

end WeightedCalderon.GreenSource
