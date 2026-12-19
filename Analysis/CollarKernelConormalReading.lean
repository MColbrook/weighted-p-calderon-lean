module
public import CollarKernelColumnEquation

/-! True first conormal reading in terms of the ACTUAL coherent kernel
words. Equality of a constructed C2 representative on the closure gives
its classical first derivatives there: genuine interior germs give the
identity inside, then actual continuity closes it at the boundary. The
intrinsic physical normal is identified with the actual chart normal.
Consequently the canonical load/column surface identity is independent
of the chosen finite-order extension. No boundary jet or conormal
certificate is introduced. New assembly by Codex AI,
reusing attributed true Morrey words, physical normal and Gauss--Green. -/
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
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))

 theorem coherentImageKernelWord_extension_partial_eq
    (hΩ : IsOpen Ω) (L : DerivLp (m+1) 2 Ω →L[ℝ] DerivLp (m+1) 2 Ω)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (β : List (Fin (m+1))) (y : Space (m+1))
    (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hgK : EqOn g (fun x => coherentImageKernelWord L A [] β (x,y)) (closure Ω))
    (i : Fin (m+1)) (x : Space (m+1)) (hx : x ∈ closure Ω) :
    PDE.partialDeriv i g x=coherentImageKernelWord L A [i] β (x,y) := by
  have hpart : Continuous (PDE.partialDeriv i g) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (PDE.Analysis.contDiff_gradient_of_contDiff_two hg).continuous
    change Continuous (fun x => gradient g x i) at h
    simpa only [PDE.gradient_apply_eq_partialDeriv] using h
  have hK := coherentImageKernelWord_column_continuous L A [i] β y
  apply closure_minimal (s := Ω) (t := {t | PDE.partialDeriv i g t=coherentImageKernelWord L A [i] β (t,y)})
    ?_ (isClosed_eq hpart hK) hx
  intro t ht
  have he : g =ᶠ[𝓝 t] fun z => coherentImageKernelWord L A [] β (z,y) :=
    (show ∀ᶠ z in 𝓝 t,z∈Ω from hΩ.mem_nhds ht).mono (fun z hz => hgK (subset_closure hz))
  change (fderiv ℝ g t) (EuclideanSpace.single i (1 : ℝ))=_
  rw [he.fderiv_eq,(coherentImageKernelWord_hasFDerivAt_left hΩ L A hA [] β y ht).fderiv,
    coherentImageKernelWordDerivativeX_axis]
  rfl

 theorem coherentImageKernelWord_extension_actual_chart_conormal
    (hΩ : IsOpen Ω) (L : DerivLp (m+1) 2 Ω →L[ℝ] DerivLp (m+1) 2 Ω)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (G : CalderonN.MetricField (m+1))
    (β : List (Fin (m+1))) (y : Space (m+1))
    (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hgK : EqOn g (fun x => coherentImageKernelWord L A [] β (x,y)) (closure Ω))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (k : Fin (m+1))
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0<e x k)
    (x : Space (m+1)) (hxe : x ∈ e.source) (hxb : x ∈ frontier Ω) :
    SobolevSpace.Trace.C1.normalFlux (Ω := Ω) (classicalSmoothMatrixFlux G g) x=
      ∑ j : Fin (m+1),actualChartTensorConormalComponent G e k j x*coherentImageKernelWord L A [j] β (x,y) := by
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
  rw [coherentImageKernelWord_extension_partial_eq hΩ L A hA β y g hg hgK j x
    (frontier_subset_closure hxb)]
  ring

end WeightedCalderon.GreenSource
