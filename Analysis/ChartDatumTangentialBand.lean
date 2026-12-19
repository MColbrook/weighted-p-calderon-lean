module

public import HalfspaceTangentialDatumAmplitude
public import JointFluxLocalization

/-! Actual tangential datum band from the true local component amplitude.
Compact smooth datum derivatives have genuine global Lipschitz constants,
chosen BEFORE the unknown/caps/local amplitude or boundary center. The
actual H2 tangential trace theorem bounds the datum derivative at that
center by the true local bulk component cap; its variation is then
controlled throughout the chart. No unknown gradient continuity or
boundary derivative certificate is supplied.
Reuse Statement AI's actual HalfspaceTangentialDatumAmplitude proof,
pinned PDEAtlas compact partial derivatives and Mathlib genuine compact
C1 Lipschitz calculus. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_tangential_datum_local_band {m : ℕ} [Fact (0 < m+1)]
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ,0 < C ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (E : Set (EuclideanSpace ℝ (Fin (m+1))))
        (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      tsupport θ.toFun ⊆ E → (∀ x,0≤θ.toFun x ∧ θ.toFun x≤1) →
      ∀ P : EuclideanSpace ℝ (Fin m),θ.toFun (joinTangentialNormal (P,0))=1 →
      ∀ μ : ℝ,0≤μ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤μ) →
      ∀ i : Fin (m+1),i≠Fin.last m → ∀ y : EuclideanSpace ℝ (Fin (m+1)),
        |PDE.partialDeriv i f y|≤μ+C*dist y (joinTangentialNormal (P,0)) := by
  classical
  have hL (i : Fin (m+1)) : ∃ C : ℝ≥0,LipschitzWith C (PDE.partialDeriv i f) := by
    have hfi : ContDiff ℝ ∞ (PDE.partialDeriv i f) := by
      simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
    have hfci : HasCompactSupport (PDE.partialDeriv i f) := by
      simpa only [PDE.iteratedPartialDeriv] using SobolevSpace.hasCompactSupport_iteratedPartialDeriv hfc [i]
    have hfi1 : ContDiff ℝ 1 (PDE.partialDeriv i f) := hfi.of_le (by simp)
    exact ContDiff.lipschitzWith_of_hasCompactSupport hfci hfi1 (by norm_num)
  choose C0 hC0 using hL
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i : Fin (m+1) => (C0 i : ℝ))).bddAbove
  refine ⟨max B 1,lt_max_of_lt_right one_pos,?_⟩
  intro W H hW hH E θ hθE hθ P hθP μ hμ hcap i hi y
  have hcenter := halfspace_tangential_datum_center_abs_le_of_local_component_bound
    W H hW f hf hH i (by
      intro he
      apply hi
      apply Fin.ext
      simpa [PDE.Common.lastIndex] using congrArg Fin.val he)
    E θ hθE hθ P hθP μ hμ (hcap i)
  have hc : (C0 i : ℝ)≤ max B 1 := (hB ⟨i,rfl⟩).trans (le_max_left _ _)
  have hd : |PDE.partialDeriv i f y-PDE.partialDeriv i f (joinTangentialNormal (P,0))|≤
      (C0 i : ℝ)*dist y (joinTangentialNormal (P,0)) := by
    simpa only [Real.dist_eq] using (hC0 i).dist_le_mul y (joinTangentialNormal (P,0))
  calc
    _ = |PDE.partialDeriv i f (joinTangentialNormal (P,0))+
        (PDE.partialDeriv i f y-PDE.partialDeriv i f (joinTangentialNormal (P,0)))| := by
      congr 1
      ring
    _ ≤ |PDE.partialDeriv i f (joinTangentialNormal (P,0))|+
        |PDE.partialDeriv i f y-PDE.partialDeriv i f (joinTangentialNormal (P,0))| := abs_add_le _ _
    _ ≤ μ+max B 1*dist y (joinTangentialNormal (P,0)) :=
      add_le_add hcenter (hd.trans (mul_le_mul_of_nonneg_right hc dist_nonneg))

end WeightedCalderon.CriticalRegularity
