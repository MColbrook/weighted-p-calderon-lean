module
public import CollarKernelConormalReading

/-! The canonical column/load formula expressed directly in actual kernel
words, without a chosen-extension field in its conclusion. Every pole
parameter, including the physical frontier, is retained. The C2 extension
is constructed internally, its genuine first derivatives on the closure
are proved to equal the coherent words, and the actual surface normal
identity gives the literal chart-conormal integral. No boundary jet or
reading certificate is introduced. New Codex AI
assembly with attributed native trace/Morrey/Riesz/Gauss--Green reuse. -/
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
local instance : NeZero (m+1) := ⟨by omega⟩
local instance (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))

 theorem coherentImageKernelWord_column_chart_conormal_load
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
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (k : Fin (m+1))
    (hside : ∀ x ∈ e.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0<e x k)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ N ∩ e.source) :
    Integrable (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*
      coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y)) (domainMeasure D.carrier) ∧
    Integrable (fun x => φ.toFun x*(∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*
      coherentImageKernelWord (baseCoordCLM.comp R) A [i] β (x,y)))
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    (∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*
      coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) ∂domainMeasure D.carrier)=
      ∫ x,φ.toFun x*(∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*
        coherentImageKernelWord (baseCoordCLM.comp R) A [i] β (x,y))
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  obtain ⟨g,hg,_hgc,hgK,hload⟩ := coherentImageKernelWord_column_actual_conormal_load
    D G hG R V hR ψ N hN hNV hψone A hA β y
  have h := hload φ (hφ.trans inter_subset_left)
  have hb : (fun x => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*g x)
      =ᵐ[domainMeasure D.carrier] fun x => matrixBoundaryForcingLp
        (D.carrier : Set (Space (m+1))) G hG φ x*coherentImageKernelWord (baseCoordCLM.comp R) A [] β (x,y) := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    rw [hgK (subset_closure hx)]
  have hboundary : ∀ᵐ x ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier,
      x ∈ frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hs : (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux G g) x)
      =ᵐ[SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier]
        fun x => φ.toFun x*(∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*
          coherentImageKernelWord (baseCoordCLM.comp R) A [i] β (x,y)) := by
    filter_upwards [hboundary] with x hxb
    by_cases hz : φ.toFun x=0
    · simp only [hz,zero_mul]
    · have hxe : x ∈ e.source := (hφ (subset_tsupport φ.toFun hz)).2
      rw [coherentImageKernelWord_extension_actual_chart_conormal D.carrier.isOpen (baseCoordCLM.comp R)
        A (fun j k z => (hA j z).trans (hA k z).symm) G β y g hg hgK e he hei k hside x hxe hxb]
  exact ⟨h.1.congr hb,h.2.1.congr hs,
    (integral_congr_ae hb).symm.trans (h.2.2.trans (integral_congr_ae hs))⟩

end WeightedCalderon.GreenSource
