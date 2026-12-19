module
public import ActualSingularCompletionH10
public import PhysicalCutoffTrace

/-! The actual singular full-pair interior H1 map. The SAME physical cutoff
lift as exact intrinsic DATA is added to the actual H01 representative of
EVERY completion element. Whole physical trace, literal sqrtA-gradient
and the genuine critical-gradient constraint are proved for all pairs.
No chosen minimizer, completion-isomorphism or readout certificate is input.
Codex AI; attributed actual singular completion
representation, regular physical tensor lift and trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
variable (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
variable (hγ : SmoothPositiveWeight D.carrier γ)
variable (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
variable (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
variable (O : Opens (Space (m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
variable (S : Set (Space (m+1)))

def actualSingularPairInteriorH1 :
    (partialDirichletH1 O S) ×
      (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
        HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))) :=
  let c := actualSingularExteriorCutoff D a ha hne
  ((physicalCutoffHilbertLifting D c.cutoff.toFun
      c.cutoff.contDiff c.cutoff.hasCompactSupport).comp
    (exteriorInnerTrace D O S)).comp (ContinuousLinearMap.fst ℝ _ _) +
  (((h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule.subtypeL).comp
    (actualSingularH10Representative D hp hp2 γ a hγ ha)).comp
      (ContinuousLinearMap.snd ℝ _ _)

theorem actualSingularPairInteriorH1_trace
    (u : partialDirichletH1 O S)
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    physicalTraceTwo D (actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S (u,z))=
      physicalBoundaryValueTwo D (exteriorInnerTrace D O S u) := by
  let c := actualSingularExteriorCutoff D a ha hne
  let F := exteriorInnerTrace D O S u
  let H := physicalCutoffHilbertLifting D c.cutoff.toFun
    c.cutoff.contDiff c.cutoff.hasCompactSupport
  let I := actualSingularH10Representative D hp hp2 γ a hγ ha
  have hz : physicalTraceTwo D (I z).val=0 :=
    (physicalTraceTwo_eq_zero_iff D (I z).val).mpr (I z).property
  have hid := physicalBoundaryCutoff_eq_id_of_one_on_frontier D
    c.cutoff.toFun c.cutoff.contDiff c.cutoff.hasCompactSupport c.one_frontier
  have hH : physicalTraceTwo D (H F)=physicalBoundaryValueTwo D F := by
    calc
      physicalTraceTwo D (H F)=physicalBoundaryValueTwo D
          (physicalBoundaryCutoff D c.cutoff.toFun
            c.cutoff.contDiff c.cutoff.hasCompactSupport F) := by
        rw [physicalBoundaryCutoff_value,physicalCutoffHilbertLifting_trace]
      _ = physicalBoundaryValueTwo D F := by rw [hid]; rfl
  change physicalTraceTwo D (H F+(I z).val)=physicalBoundaryValueTwo D F
  rw [map_add,hH,hz,add_zero]

theorem actualSingularPairInteriorH1_tensor
    (u : partialDirichletH1 O S)
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x)
      (wkpGradientCLM (actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S (u,z)) x))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        (((actualSingularExteriorInteriorLift D hp hp2 γ a hγ ha hne O S u)+z.val :
          Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) :
          Space (m+1) → Space (m+1)) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let c := actualSingularExteriorCutoff D a ha hne
  let F := exteriorInnerTrace D O S u
  let H := physicalCutoffHilbertLifting D c.cutoff.toFun
    c.cutoff.contDiff c.cutoff.hasCompactSupport
  let I := actualSingularH10Representative D hp hp2 γ a hγ ha
  have hH := coeFn_regularPhysicalTensorLift_ae D hp hp2 b.upper c.lower
    b.upper_nonneg c.lower_pos γ a b.weight_measurable b.field_measurable
    b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
    c.cutoff.hasCompactSupport c.window F
  change (actualSingularBoundaryLift D hp hp2 γ a hγ ha hne F :
      Space (m+1) → Space (m+1)) =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
    (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (H F) x)) at hH
  have hI := actualSingularH10Representative_tensor D hp hp2 γ a hγ ha z
  have hgrad := Lp.coeFn_add (wkpGradientCLM (H F)) (wkpGradientCLM (I z).val)
  have hadd := Lp.coeFn_add (actualSingularBoundaryLift D hp hp2 γ a hγ ha hne F) z.val
  change (fun x => tensorSqrt p (γ x) (a x)
    (wkpGradientCLM (H F+(I z).val) x)) =ᵐ[_] _
  rw [map_add]
  filter_upwards [hH,hI,hgrad,hadd] with x hHx hIx hgx hax
  simp only [Pi.add_apply] at hgx hax
  rw [hgx,map_add,←hHx,hIx]
  exact hax.symm

theorem actualSingularPairInteriorH1_critical
    (u : partialDirichletH1 O S)
    (z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule) :
    ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM (actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S (u,z)) x=0 := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let c := actualSingularExteriorCutoff D a ha hne
  let F := exteriorInnerTrace D O S u
  let H := physicalCutoffHilbertLifting D c.cutoff.toFun
    c.cutoff.contDiff c.cutoff.hasCompactSupport
  let I := actualSingularH10Representative D hp hp2 γ a hγ ha
  have hzero := (zero_admissible_physicalCutoffGradient_ae D hp hp2 b.upper c.lower
    b.upper_nonneg c.lower_pos γ a b.weight_measurable b.field_measurable
    b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
    c.cutoff.hasCompactSupport c.window F).1
  have hcast := coeFn_physicalLpOfL2 D hp2
    (physicalCutoffGradientLifting D c.cutoff.toFun
      c.cutoff.contDiff c.cutoff.hasCompactSupport F)
  have hI := actualSingularH10Representative_critical D hp hp2 γ a hγ ha z
  change ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
    wkpGradientCLM (H F+(I z).val) x=0
  rw [map_add]
  filter_upwards [hzero,hcast,hI,
    Lp.coeFn_add (wkpGradientCLM (H F)) (wkpGradientCLM (I z).val)] with x hz hc hi hg hx
  have hzx : wkpGradientCLM (H F) x=0 := by
    have hh := hz hx
    simp only [map_zero,add_zero] at hh
    exact hc.symm.trans hh
  simp only [Pi.add_apply] at hg
  rw [hg,hzx,hi hx,add_zero]

end WeightedCalderon.PhysicalExterior
