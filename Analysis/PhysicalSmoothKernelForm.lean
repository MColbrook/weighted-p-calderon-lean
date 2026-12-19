module
public import SmoothCompactKernelL2Operator
public import CompactBoundaryTraceDensity
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry

/-! The genuine bounded physical H1/2 bilinear form of an actual compact
smooth boundary kernel, and its identification on ALL physical data by
proved dense smooth trace testing. The L2 operator is constructed, not a
certificate; the real surface product/integral is proved. The order of
the two slots is explicit and no kernel symmetry is assumed. Smooth
trace density is the actual native/geometric theorem.
New Codex AI assembly, retaining attributed actual
physical trace, Palomar compact Lp smoothness and Mathlib Riesz/Lp proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

local instance physicalKernelSurfaceFinite (D : SmoothBoundedDomain (m+1)) :
    IsFiniteMeasure (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
      (D.carrier : Set (Space (m+1)))) := by
  let _ := D.geometricAtlas
  exact ⟨SobolevSpace.Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas
    (Ω := (D.carrier : Set (Space (m+1))))⟩

 def physicalSmoothKernelOperator (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    Lp ℝ 2 (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))) →L[ℝ]
      Lp ℝ 2 (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))) :=
  Classical.choose (exists_smoothCompactKernelL2Operator
    (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))) K hK hKc)

 theorem physicalSmoothKernelOperator_ae (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F : Lp ℝ 2 (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1))))) :
    (physicalSmoothKernelOperator D K hK hKc F : Space (m+1) → ℝ)=ᵐ[
      SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))]
      smoothCompactKernelReading
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))) K hK hKc F :=
  Classical.choose_spec (exists_smoothCompactKernelL2Operator
    (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))) K hK hKc) F

 def physicalSmoothKernelBoundaryForm (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  let V := physicalBoundaryValueTwo D
  let R := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).toContinuousLinearEquiv.toContinuousLinearMap
  (((ContinuousLinearMap.compL ℝ (BoundaryData D 2) (Lp ℝ 2 ν) ℝ).flip V).comp
    (R.comp ((physicalSmoothKernelOperator D K hK hKc).comp V))).flip

 theorem physicalSmoothKernelBoundaryForm_apply (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F G : BoundaryData D 2) :
    physicalSmoothKernelBoundaryForm D K hK hKc F G=
      ⟪physicalSmoothKernelOperator D K hK hKc (physicalBoundaryValueTwo D G),physicalBoundaryValueTwo D F⟫_ℝ := rfl

 theorem physicalSmoothKernelBoundaryForm_integral (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (F G : BoundaryData D 2) :
    let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
    Integrable (fun x => physicalBoundaryValueTwo D F x*
      smoothCompactKernelReading ν K hK hKc (physicalBoundaryValueTwo D G) x) ν ∧
      physicalSmoothKernelBoundaryForm D K hK hKc F G=
        ∫ x,physicalBoundaryValueTwo D F x*
          smoothCompactKernelReading ν K hK hKc (physicalBoundaryValueTwo D G) x ∂ν := by
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  have heq : (fun x => ⟪physicalSmoothKernelOperator D K hK hKc (physicalBoundaryValueTwo D G) x,
      physicalBoundaryValueTwo D F x⟫_ℝ)=ᵐ[ν]
      fun x => physicalBoundaryValueTwo D F x*smoothCompactKernelReading ν K hK hKc (physicalBoundaryValueTwo D G) x := by
    filter_upwards [physicalSmoothKernelOperator_ae D K hK hKc (physicalBoundaryValueTwo D G)] with x hx
    rw [hx]
    simp only [RCLike.inner_apply,conj_trivial]
    rfl
  refine ⟨(L2.integrable_inner (𝕜 := ℝ)
    (physicalSmoothKernelOperator D K hK hKc (physicalBoundaryValueTwo D G)) (physicalBoundaryValueTwo D F)).congr heq,?_⟩
  rw [physicalSmoothKernelBoundaryForm_apply,L2.inner_def]
  exact integral_congr_ae heq

 theorem physicalSmoothKernelBoundaryForm_on_tests (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
    physicalSmoothKernelBoundaryForm D K hK hKc
      (physicalFractionalTraceTwo D (compactBoundaryLift D a))
      (physicalFractionalTraceTwo D (compactBoundaryLift D b))=
      ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν := by
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  have hb := compactBoundaryFractionalTrace_value_ae D b
  have hreading (x : Space (m+1)) :
      smoothCompactKernelReading ν K hK hKc
        (physicalBoundaryValueTwo D (physicalFractionalTraceTwo D (compactBoundaryLift D b))) x=
        ∫ y,b.toFun y*K (x,y) ∂ν := by
    refine (smoothCompactKernelReading_integral ν K hK hKc _ x).2.trans ?_
    apply integral_congr_ae
    filter_upwards [hb] with y hy
    rw [hy,mul_comm]
  rw [(physicalSmoothKernelBoundaryForm_integral D K hK hKc _ _).2]
  apply integral_congr_ae
  filter_upwards [compactBoundaryFractionalTrace_value_ae D a] with x hx
  rw [hx,hreading]

 theorem physicalBoundaryForm_eq_smoothKernel_of_test_identity
    (D : SmoothBoundedDomain (m+1))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hQ : ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      Q (physicalFractionalTraceTwo D (compactBoundaryLift D a))
        (physicalFractionalTraceTwo D (compactBoundaryLift D b))=
        ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν) :
    Q=physicalSmoothKernelBoundaryForm D K hK hKc := by
  let T := fun a : 𝓓((⊤ : Opens (Space (m+1))),ℝ) => physicalFractionalTraceTwo D (compactBoundaryLift D a)
  let P := physicalSmoothKernelBoundaryForm D K hK hKc
  have hdense : DenseRange T := denseRange_compactBoundaryFractionalTrace D
  have hfirst (a : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (G : BoundaryData D 2) : Q (T a) G=P (T a) G := by
    have hc : IsClosed {G : BoundaryData D 2 | Q (T a) G=P (T a) G} :=
      isClosed_eq (Q (T a)).continuous (P (T a)).continuous
    have hs : range T⊆{G : BoundaryData D 2 | Q (T a) G=P (T a) G} := by
      rintro G ⟨b,rfl⟩
      exact (hQ a b).trans (physicalSmoothKernelBoundaryForm_on_tests D K hK hKc a b).symm
    exact closure_minimal hs hc (hdense G)
  apply ContinuousLinearMap.ext
  intro F
  apply ContinuousLinearMap.ext
  intro G
  have hc : IsClosed {F : BoundaryData D 2 | Q F G=P F G} :=
    isClosed_eq (Q.flip G).continuous (P.flip G).continuous
  have hs : range T⊆{F : BoundaryData D 2 | Q F G=P F G} := by
    rintro F ⟨a,rfl⟩
    exact hfirst a G
  exact closure_minimal hs hc (hdense F)

 theorem physicalBoundaryForm_exists_smooth_reading_of_test_identity
    (D : SmoothBoundedDomain (m+1))
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSym : ∀ F G,Q F G=Q G F)
    (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hQ : ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      Q (physicalFractionalTraceTwo D (compactBoundaryLift D a))
        (physicalFractionalTraceTwo D (compactBoundaryLift D b))=
        ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν) :
    ∀ F : BoundaryData D 2,∃ u : Space (m+1) → ℝ,ContDiff ℝ ∞ u ∧
      ∀ G : BoundaryData D 2,
        let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
        Integrable (fun x => u x*physicalBoundaryValueTwo D G x) ν ∧
          Q F G=∫ x,u x*physicalBoundaryValueTwo D G x ∂ν := by
  intro F
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  let u := smoothCompactKernelReading ν K hK hKc (physicalBoundaryValueTwo D F)
  refine ⟨u,smoothCompactKernelReading_contDiff ν K hK hKc _,?_⟩
  intro G
  have hi := physicalSmoothKernelBoundaryForm_integral D K hK hKc G F
  have heq : (fun x => physicalBoundaryValueTwo D G x*u x)=ᵐ[ν]
      fun x => u x*physicalBoundaryValueTwo D G x := Filter.Eventually.of_forall (fun x => mul_comm _ _)
  refine ⟨hi.1.congr heq,?_⟩
  have hEq := physicalBoundaryForm_eq_smoothKernel_of_test_identity D Q K hK hKc hQ
  exact (hSym F G).trans ((congrArg
    (fun P : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) => P G F) hEq).trans
      (hi.2.trans (integral_congr_ae heq)))
end WeightedCalderon.GreenSource
