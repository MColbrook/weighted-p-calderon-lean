module
public import PartialDirichletTraceMultiplier
public import SupportedExteriorSobolev

/-! The entire geometric partial-Dirichlet H1 class is the kernel of the
actual C1 surface trace restricted to the specified outer face. No inner
trace is set to zero. Compact cutoffs supported away from the inner face
give genuine full-zero-trace fields by trace commutation and the pinned
trace-kernel theorem. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def partialTraceCLM (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (S : Set (ℝ^(m+1))) :
    HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1)))) →L[ℝ]
      Lp ℝ 2 ((surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))).restrict S) :=
  (Lp.restrictionCLMOfLE Measure.restrict_le_self).comp (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))))

def partialDirichletH1 (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (S : Set (ℝ^(m+1))) : Submodule ℝ (HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1))))) :=
  (partialTraceCLM Ω S).ker

theorem partialDirichletH1_isClosed (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (S : Set (ℝ^(m+1))) :
    IsClosed (partialDirichletH1 Ω S : Set (HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1)))))) :=
  (partialTraceCLM Ω S).isClosed_ker

instance partialDirichletH1_complete (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (S : Set (ℝ^(m+1))) : CompleteSpace (partialDirichletH1 Ω S) :=
  (partialDirichletH1_isClosed Ω S).completeSpace_coe

theorem mem_partialDirichletH1_iff (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (S : Set (ℝ^(m+1))) (u : HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1))))) :
    u ∈ partialDirichletH1 Ω S ↔
      (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) u : ℝ^(m+1) → ℝ)
        =ᵐ[(surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))).restrict S] fun _ => 0 := by
  have hr := Lp.restrictionCLMOfLE_apply_ae
    (E := ℝ) (p := (2 : ENNReal))
    (μ := (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1))))).restrict S)
    Measure.restrict_le_self (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) u)
  change partialTraceCLM Ω S u = 0 ↔ _
  constructor
  · intro hu
    change (partialTraceCLM Ω S u : ℝ^(m+1) → ℝ) =ᵐ[_] _ at hr
    rw [hu] at hr
    exact hr.symm.trans (Lp.coeFn_zero ℝ 2 _)
  · intro hu
    apply Lp.ext
    exact hr.trans (hu.trans (Lp.coeFn_zero ℝ 2 _).symm)

theorem cutoff_partialDirichlet_mem_H10
    (Ω : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (EuclideanSpace Real (Fin (m+1))))]
    (A S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (hface : frontier (Ω : Set (EuclideanSpace Real (Fin (m+1)))) ∩ A ⊆ S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχA : tsupport χ ⊆ A) (u : partialDirichletH1 Ω S) :
    compactScalarSobolevMultiplier Ω (2 : ENNReal) χ hχ hχc
      (u : HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1))))) ∈
        (h10SubmoduleOn (n := m+1) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1)))))).toSubmodule := by
  apply (trace_eq_zero_iff_mem_H10 _).mp
  rw [trace_scalarMultiplier]
  apply Lp.ext
  have hz := (ae_restrict_iff' hS).mp
    ((mem_partialDirichletH1_iff Ω S u).mp u.property)
  have hf : ∀ᵐ x ∂surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1)))), x ∈ frontier (Ω : Set (EuclideanSpace Real (Fin (m+1)))) := by
    simpa only [surfaceMeasure,Nat.add_sub_cancel] using
      (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
        isClosed_frontier.measurableSet)
  filter_upwards [
    compactMeasureMultiplier_apply_ae (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1)))))
      χ hχ.continuous hχc (trace (m := m) (Ω := (Ω : Set (EuclideanSpace Real (Fin (m+1))))) (u : HkSpaceOn (m+1) 1 (Ω : Set (EuclideanSpace Real (Fin (m+1)))))),
    hz,hf,Lp.coeFn_zero ℝ 2 (surfaceMeasure (Ω : Set (EuclideanSpace Real (Fin (m+1)))))] with x hm hxz hxf h0
  rw [hm,h0]
  change _ = (0 : ℝ)
  by_cases hxS : x ∈ S
  · rw [hxz hxS,mul_zero]
  · have hχzero : χ x = 0 := by
      by_contra hne
      exact hxS (hface ⟨hxf,hχA (subset_tsupport χ hne)⟩)
    rw [hχzero,zero_mul]

end WeightedCalderon.PhysicalExterior
