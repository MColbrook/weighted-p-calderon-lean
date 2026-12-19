module
public import FullPaperBoundaryH12FormBridge
public import OriginalCompactSmoothPhysicalTrace
/-! Pure smooth frontier restrictions are the SAME actual compact native
fractional traces and original higher-exponent smooth directions.
The full rough carrier remains unchanged; no second boundary baseline or
caller trace certificate is introduced. Codex AI;
actual classical trace and original compact graph identities are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem native_realLpExponentCast_coe_eq {X : Type} [MeasurableSpace X]
    (μ : Measure X) {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
    (hPQ : P=Q) (F : Lp ℝ P μ) :
    (WeakProblem.realLpExponentCast μ hPQ F : X → ℝ)=(F : X → ℝ) := by
  subst Q
  rfl

theorem compact_ambient_boundary_value_ae {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))) :
    (WeakProblem.boundaryValue (toSourceDomain D)
      (physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ)) : Space (m+1) → ℝ)
      =ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D (fun x => φ x.val) := by
  let Ds := toSourceDomain D
  let Φ := physicalFractionalTraceTwo Ds (compactBoundaryLift Ds φ)
  have hCast : (physicalBoundaryValueTwo Ds Φ : Space (m+1) → ℝ)=
      (WeakProblem.boundaryValue Ds Φ : Space (m+1) → ℝ) := by
    simpa only [physicalBoundaryValueTwo,ContinuousLinearMap.comp_apply] using!
      (native_realLpExponentCast_coe_eq
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
          (Ds.carrier : Set (Space (m+1))))
        (by norm_num : ENNReal.ofReal (2 : ℝ)=(2 : ENNReal))
        (WeakProblem.boundaryValue Ds Φ))
  have hRead := compactBoundaryFractionalTrace_value_ae Ds φ
  change (physicalBoundaryValueTwo Ds Φ : Space (m+1) → ℝ)
    =ᵐ[SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
      (Ds.carrier : Set (Space (m+1)))] φ.toFun at hRead
  rw [hCast] at hRead
  have hμ : SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure
      (Ds.carrier : Set (Space (m+1)))=boundarySurfaceMeasure D := rfl
  let fR : Space (m+1) → ℝ := WeakProblem.boundaryValue Ds Φ
  have hReadPure : fR =ᵐ[boundarySurfaceMeasure D] φ.toFun := by
    rw [←hμ]
    exact hRead
  have hFrontier : ∀ᵐ x ∂boundarySurfaceMeasure D,
      x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hReadPure,hFrontier] with x hx hΓx
  change fR x=boundaryZeroExtension D (fun y => φ y.val) x
  rw [hx]
  simp only [boundaryZeroExtension,dif_pos hΓx]
  rfl

theorem compact_ambient_memBoundaryH12 {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))) :
    MemBoundaryH12 D (fun x => φ x.val) :=
  (memBoundaryH12_iff_exists_native_boundaryDatum D _).mpr
    ⟨physicalFractionalTraceTwo (toSourceDomain D)
      (compactBoundaryLift (toSourceDomain D) φ),compact_ambient_boundary_value_ae D φ⟩

theorem compact_ambient_boundaryH12NativeDatum_eq {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))) :
    boundaryH12NativeDatum D (fun x => φ x.val)=
      physicalFractionalTraceTwo (toSourceDomain D)
        (compactBoundaryLift (toSourceDomain D) φ) :=
  boundaryH12NativeDatum_eq D _ (compact_ambient_memBoundaryH12 D φ) _
    (compact_ambient_boundary_value_ae D φ)

theorem compact_ambient_boundaryH12NativeDatum_eq_higher {m : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))) :
    boundaryH12NativeDatum D (fun x => φ x.val)=
      physicalHigherBoundaryEmbedding (toSourceDomain D) hp
        (originalSmoothBoundaryDatum (toSourceDomain D) (lt_trans (by norm_num) hp)
          φ.toFun φ.contDiff) := by
  rw [physicalHigherBoundaryEmbedding_originalSmoothBoundaryDatum_compact]
  exact compact_ambient_boundaryH12NativeDatum_eq D φ

end PalomarPaper
end
