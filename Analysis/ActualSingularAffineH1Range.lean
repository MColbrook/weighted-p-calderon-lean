module
public import ActualSingularInteriorH1

/-! The actual singular DATA affine completion covers EVERY genuine
finite-energy constrained H1 interior state with the same physical trace.
This reuses the exact range of the bounded singular H01 representative,
not merely equality of minimum costs or residual projections.
Codex AI; earlier /palomar_review actual completion
range, physical trace kernel and lower-exponent graph proofs attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_pair_of_admissible_physical_trace
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (O : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (S : Set (Space (m+1))) (u : partialDirichletH1 O S)
    (U : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (htrace : physicalTraceTwo D U=physicalBoundaryValueTwo D (exteriorInnerTrace D O S u))
    (hU : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1))))) :
    ∃ z : (actualSingularInteriorSpace D hp γ a hγ ha).toSubmodule,
      actualSingularPairInteriorH1 D hp hp2 γ a hγ ha hne O S (u,z)=U := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let c := actualSingularExteriorCutoff D a ha hne
  let F := exteriorInnerTrace D O S u
  let H := physicalCutoffHilbertLifting D c.cutoff.toFun
    c.cutoff.contDiff c.cutoff.hasCompactSupport F
  let I := actualSingularH10Representative D hp hp2 γ a hγ ha
  have hHtrace : physicalTraceTwo D H=physicalBoundaryValueTwo D F := by
    have hh := actualSingularPairInteriorH1_trace D hp hp2 γ a hγ ha hne O S u 0
    change physicalTraceTwo D (H+(I 0).val)=physicalBoundaryValueTwo D F at hh
    simpa only [map_zero,ZeroMemClass.coe_zero,add_zero] using hh
  let W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))) :=
    ⟨U-H,(physicalTraceTwo_eq_iff_sub_mem_H10 D U H).mp (htrace.trans hHtrace.symm)⟩
  let G0 := physicalLpOfL2 D hp2 (wkpGradientCLM U)
  let H0 := physicalLpOfL2 D hp2 (wkpGradientCLM H)
  have hH : SingularRecovery.IsAdmissible γ a H0
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) :=
    zero_admissible_physicalCutoffGradient_ae D hp hp2 b.upper c.lower
      b.upper_nonneg c.lower_pos γ a b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper c.cutoff.toFun c.cutoff.contDiff
      c.cutoff.hasCompactSupport c.window F
  have hdiff : physicalLpOfL2 D hp2 (wkpGradientCLM W.val)=G0-H0 := by
    apply Lp.ext
    have hgrad : wkpGradientCLM W.val=wkpGradientCLM U-wkpGradientCLM H := map_sub _ _ _
    rw [hgrad]
    filter_upwards [coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM W.val),
      coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM U),
      coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM H),
      Lp.coeFn_sub (wkpGradientCLM U) (wkpGradientCLM H),Lp.coeFn_sub G0 H0]
      with x hw hu hh hg hd
    rw [hgrad] at hw
    simp only [Pi.sub_apply] at hg hd
    exact hw.trans (hg.trans ((congrArg₂ (·-·) hu hh).symm.trans hd.symm))
  have hD : SingularRecovery.IsAdmissible γ a
      (physicalLpOfL2 D hp2 (wkpGradientCLM W.val))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) := by
    rw [hdiff]
    simpa only [sub_zero] using SingularRecovery.isAdmissible_sub
      hp γ a b.weight_measurable b.field_measurable b.weight_nonneg G0 H0 0 0 hU hH
  have hcrit : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
      wkpGradientCLM W.val x=0 := by
    filter_upwards [hD.1,coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM W.val)] with x hc hx hax
    have hh := hc hax
    simp only [map_zero,add_zero] at hh
    exact hx.symm.trans hh
  have henergy : Integrable (fun x => ⟪wkpGradientCLM W.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) := by
    apply hD.2.congr
    filter_upwards [coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM W.val)] with x hx
    simpa only [map_zero,add_zero] using
      congrArg (fun v => ⟪v,fluxDerivative p (γ x) (a x) v⟫_ℝ) hx
  have hlo : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,b.lower≤γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,‖a x‖≤b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  obtain ⟨z,hz⟩ := SingularSource.exists_completion_of_finite_energy_H10
    D hp hp2 b.lower b.radius b.lower_pos b.radius_pos γ a
      b.weight_measurable b.field_measurable hlo hbound W hcrit henergy
  refine ⟨z,?_⟩
  change H+(I z).val=U
  change I z=W at hz
  rw [hz]
  change H+(U-H)=U
  abel

end WeightedCalderon.PhysicalExterior
