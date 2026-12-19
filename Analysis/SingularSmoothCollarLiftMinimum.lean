module
public import SingularSmoothCollarLiftIndependence

/-! The literal constrained H01 affine minimum for EVERY actual smooth compact
collar lift of the same physical boundary datum. Admissibility is constructed
from its real support/regular band, never supplied. The minimum agrees with
the canonical singular physical patch form; comparison and uniqueness retain
ALL corrections in the paper's V (zero critical gradient and finite energy).
The fixed background's closure continuity remains explicit for the H01
coercive upgrade. Codex AI; attributed actual singular
projection/minimum, H01/graph, trace and smooth regular-lift proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.SuperquadraticSource
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem exists_singularH10_corrector_minimum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (c C N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ N)
    (G : Lp (Space (m+1)) (ENNReal.ofReal p)
      (volume.restrict (D.carrier : Set (Space (m+1)))))
    (hG : SingularRecovery.IsAdmissible γ a G
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1))))) :
    ∃ W : H¹₀((D.carrier : Set (Space (m+1)))),
      singularH10Admissible (p := p) D γ a 0 W ∧
      singularH10Cost D γ a G W = SingularRecovery.reducedQuadraticCost γ a G ∧
      ∀ Y : H¹₀((D.carrier : Set (Space (m+1)))),
        singularH10Admissible (p := p) D γ a 0 Y →
        SingularRecovery.reducedQuadraticCost γ a G ≤ singularH10Cost D γ a G Y ∧
        (singularH10Cost D γ a G Y = SingularRecovery.reducedQuadraticCost γ a G ↔ Y=W) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m+1)))) :=
    D.domainMeasure_finite
  let hNonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  obtain ⟨W,hWtotal,hCost,hMin⟩ := exists_unique_singularH10_minimizer D hp hp2
    c C N hc hC hN γ a hγm hγlo hγhi ha haBound G hG
  obtain ⟨V,hVvalue,hVgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le W
  have hVtotal := (singularH10_graph_correspondence D γ a G W V hVgrad).1.mp hWtotal
  have hVzero : SingularRecovery.IsAdmissible γ a 0 V := by
    simpa only [sub_self,sub_zero] using SingularRecovery.isAdmissible_sub hp γ a hγm
      ha.aestronglyMeasurable hNonneg G G V 0 hVtotal hG
  have hWzero := (singularH10_graph_correspondence D γ a 0 W V hVgrad).1.mpr hVzero
  refine ⟨W,hWzero,hCost,?_⟩
  intro Y hY
  obtain ⟨VY,hYvalue,hYgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le Y
  have hYzero := (singularH10_graph_correspondence D γ a 0 Y VY hYgrad).1.mp hY
  have hYtotal : SingularRecovery.IsAdmissible γ a G VY := by
    simpa only [add_zero,zero_add] using SingularRecovery.isAdmissible_add hp γ a hγm
      ha.aestronglyMeasurable hNonneg G 0 0 VY hG hYzero
  exact hMin Y ((singularH10_graph_correspondence D γ a G Y VY hYgrad).1.mpr hYtotal)

theorem singular_patch_smooth_lift_self_eq_minimum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u a)
    (O : Set (Space (m+1))) (δ : ℝ) (hδ : 0 < δ)
    (hReg : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ O,δ ≤ ‖a x‖)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (Φ : BoundaryData D 2)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ O)
    (hTrace : physicalTraceTwo D (compactBoundaryLift D φ) =
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc Φ)) :
    singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc Φ Φ =
      SingularRecovery.reducedQuadraticCost γ a
        (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m+1)))) :=
    D.domainMeasure_finite
  let C := coefficientBound D hγ
  let hNonneg := smoothWeight_nonneg_ae D hγ
  have hWindow : ∀ᵐ x ∂domainMeasure D.carrier,x ∈ tsupport χ → δ ≤ ‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxχ
    exact hReg x ⟨hx,hχO hxχ⟩
  let U := physicalCutoffHilbertLifting D χ hχ hχc Φ
  let G := physicalCutoffGradientLp D hp2 χ hχ hχc Φ
  let Gφ := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
  have hG := zero_admissible_physicalCutoffGradient_ae D hp hp2 C δ
    (coefficientBound_nonneg D hγ) hδ γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
    χ hχ hχc hWindow Φ
  have hGφ := compact_regular_collar_lift_singular_admissible D hp hp2 C
    (coefficientBound_nonneg D hγ) γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
    O δ hδ hReg φ hφ
  obtain ⟨c,hc,hclo⟩ := hγ.lower_bound_on_closure D
  have hLower : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hclo x (subset_closure hx)
  have hSelf := regularPhysicalBoundaryForm_self_eq_minimum_ae D hp hp2 C δ
    (coefficientBound_nonneg D hγ) hδ γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
    χ hχ hχc c hc hLower hu.2.1.gradient_memLp hWindow Φ
  have hUT : physicalTraceTwo D U =
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc Φ) :=
    (physicalBoundaryValueTwo_fractionalTraceTwo D U).symm
  have hRes := singular_quadraticField_residual_eq_of_physical_trace D hp hp2 γ a
    hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg
    U (compactBoundaryLift D φ) (hUT.trans hTrace.symm) hG hGφ
  have hMin := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc
    (coefficientBound_nonneg D hγ) D.bounded γ a hγ.aestronglyMeasurable hLower
    (coefficientBound_upper D hγ) hu.2.1.gradient_memLp G hG
  have hMinφ := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc
    (coefficientBound_nonneg D hγ) D.bounded γ a hγ.aestronglyMeasurable hLower
    (coefficientBound_upper D hγ) hu.2.1.gradient_memLp Gφ hGφ
  exact hSelf.trans (hMin.trans ((congrArg (fun z => ‖z‖^2) hRes).trans hMinφ.symm))

theorem exists_singular_patch_H10_minimum_for_any_smooth_collar_lift
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (O : Set (Space (m+1))) (δ : ℝ) (hδ : 0 < δ)
    (hReg : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ O,δ ≤ ‖a x‖)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (Φ : BoundaryData D 2)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ O)
    (hTrace : physicalTraceTwo D (compactBoundaryLift D φ) =
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc Φ)) :
    let G := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
    let Q := singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc
    ∃ W : H¹₀((D.carrier : Set (Space (m+1)))),
      singularH10Admissible (p := p) D γ a 0 W ∧
      singularH10Cost D γ a G W = Q Φ Φ ∧
      ∀ Y : H¹₀((D.carrier : Set (Space (m+1)))),
        singularH10Admissible (p := p) D γ a 0 Y →
        Q Φ Φ ≤ singularH10Cost D γ a G Y ∧
        (singularH10Cost D γ a G Y = Q Φ Φ ↔ Y=W) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let G := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
  have hG := compact_regular_collar_lift_singular_admissible D hp hp2
    (coefficientBound D hγ) (coefficientBound_nonneg D hγ) γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable (smoothWeight_nonneg_ae D hγ)
    (coefficientBound_upper D hγ) O δ hδ hReg φ hφ
  have hLower : ∀ᵐ x ∂domainMeasure D.carrier,b.lower ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  obtain ⟨W,hW,hCost,hMin⟩ := exists_singularH10_corrector_minimum D hp hp2 b.lower
    (coefficientBound D hγ) b.radius b.lower_pos (coefficientBound_nonneg D hγ) b.radius_pos
    γ a hγ.aestronglyMeasurable hLower (coefficientBound_upper D hγ)
    hu.2.1.gradient_memLp hBound G hG
  have hSelf := singular_patch_smooth_lift_self_eq_minimum D hp hp2 hγ hu O δ hδ
    hReg χ hχ hχc hχO Φ φ hφ hTrace
  refine ⟨W,hW,hCost.trans hSelf.symm,?_⟩
  intro Y hY
  have hYmin := hMin Y hY
  rw [←hSelf] at hYmin
  exact hYmin

end WeightedCalderon.WeakProblem
