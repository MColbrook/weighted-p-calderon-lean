module
public import MorreyImageClassicalExtension
public import CollarKernelDoubleConormalReadout

/-! True finite-order conormal representatives of arbitrary L2 inverse
outputs. The SAME cutoff state and coherent image produce the C2 ambient
representative and genuine homogeneous compact weak equation, so the
physical first-load/conormal identity is derived. A separate exact
finite-dimensional calculation identifies the physical conormal with the
coherent derivative readout on the true boundary. No H1 readout, PDE,
trace or boundary-jet certificate is supplied.
New assembly Codex AI, retaining attributed actual
Morrey image/finite extension/native load/Gauss--Green foundations. -/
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
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Set (Space (m+1))} [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)

 theorem morreyImage_extension_actual_chart_conormal
    (hΩ : IsOpen Ω) (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (G : CalderonN.MetricField (m+1)) (z : E)
    (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hgz : EqOn g (fun x => morreyOperatorWord hmor hconj A [] x z) (closure Ω))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (k : Fin (m+1))
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0<e x k)
    (x : Space (m+1)) (hxe : x∈e.source) (hxb : x∈frontier Ω) :
    SobolevSpace.Trace.C1.normalFlux (Ω := Ω) (classicalSmoothMatrixFlux G g) x=
      ∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*morreyOperatorWord hmor hconj A [i] x z := by
  rw [SobolevSpace.Trace.C1.normalFlux_eq_inner _ hxb,EuclideanSpace.real_inner_eq_sum]
  change (∑ i : Fin (m+1),(∑ j : Fin (m+1),G x i j*PDE.partialDeriv j g x)*
    SobolevSpace.Trace.C1.outwardUnitNormal (Ω := Ω) ⟨x,hxb⟩ i)=_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [actualChartTensorConormalComponent_eq_intrinsic G e he hei k j hside x hxe hxb,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [morreyImage_extension_partial_eq_on_closure hΩ A hA z g hg hgz j x (frontier_subset_closure hxb)]
  ring

 theorem actual_coherent_image_source_conormal_load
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
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) :
    let L := baseCoordCLM.comp R
    let F0 := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F
    let z := readoutDenseMap L F0
    ∃ g : Space (m+1) → ℝ,ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      EqOn g (fun x => morreyOperatorWord hmor hconj A [] x z) (closure (D.carrier : Set (Space (m+1)))) ∧
      ((baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R F0)) : Space (m+1) → ℝ)
        =ᵐ[domainMeasure D.carrier] g) ∧
      ∀ φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport φ.toFun ⊆ N →
        Integrable (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x)
          (domainMeasure D.carrier) ∧
        Integrable (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux G g) x)
          (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
        (∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x ∂domainMeasure D.carrier)=
          ∫ x,φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
            (classicalSmoothMatrixFlux G g) x
            ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  let L := baseCoordCLM.comp R
  let F0 := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F
  let z := readoutDenseMap L F0
  let U := cutoffH10 D.carrier.isOpen ψ (R F0)
  have he := (morreySourceBase_ae hmor hconj (by decide : 1≤0+1)
    (A 0) z).trans (hA 0 z)
  have hc := cutoffCLM_base_apply_ae ψ (R F0).val
  have hbase : baseRepresentative U.val
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => morreyOperatorWord hmor hconj A [] x z := by
    filter_upwards [he,hc] with x hx hcx
    exact hcx.trans hx.symm
  obtain ⟨g,hg,hgc,hgz⟩ := morreyImage_exists_finite_ambient_extension D A
    (fun j k z => (hA j z).trans (hA k z).symm) z 1
  have hUg : (wkpBaseCoordinateCLM U.val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g := by
    filter_upwards [hbase,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    exact hx.trans (hgz (subset_closure hxD)).symm
  have hweak (probe : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))))
      (hprobe : tsupport probe.1.toFun ⊆ N) :
      interiorVariableCoeffForm (multiplicationCoefficientOperator (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
        U.val (testFunctionToH10 probe)=0 :=
    native_cutoff_homogeneous_on_actual_plateau D _ (R F0) V (hR F0) ψ N hN hNV hψone probe hprobe
  exact ⟨g,hg,hgc,hgz,hUg,fun φ hφ => matrixBoundaryLoad_eq_actual_conormal D G hG N hN U g hg hUg hweak φ hφ⟩

end WeightedCalderon.GreenSource
