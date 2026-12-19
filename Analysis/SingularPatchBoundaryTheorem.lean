module
public import AEPhysicalSingularDNVariation
public import AEPhysicalConormalMinimum
public import BoundaryCollarCutoff
public import PhysicalTraceCompatibility
public import SingularH10Minimum
public import BoundaryJoinedBackgroundBounds
import Mathlib.Tactic

/-! Patch-local singular second variation with the LITERAL constrained H01
affine minimizer. A genuine collar-supported lift and every background
constant are constructed. The actual original boundary cutoff direction
is preserved through the proved physical trace maps. No H01 membership,
minimum, derivative limit, or conormal identity is assumed as a certificate.
The fixed background's closure continuity remains explicit: its derivation
for every nonlinear Dirichlet solution is separate.
New assembly: Codex AI. Reuses the attributed
actual physical variation, trace, cutoff and singular H01-minimum proofs
by prior Codex AI agents and pinned Mathlib/PDEAtlas/EllipticPDE. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.SuperquadraticSource
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1  ≤  ENNReal.ofReal p)]
local instance : Fact (1  ≤  ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalBoundaryDirectionLp_eq_of_physical_cutoff_eq
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (χ η : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η)
    (hχc : HasCompactSupport χ) (hηc : HasCompactSupport η)
    (hCut : physicalBoundaryCutoff D χ hχ hχc=physicalBoundaryCutoff D η hη hηc)
    (Φ : BoundaryData D 2) :
    physicalBoundaryDirectionLp D hp hp2 χ hχ hχc Φ=
      physicalBoundaryDirectionLp D hp hp2 η hη hηc Φ := by
  apply boundaryValue_injective D
  apply Lp.ext
  have h₁ := physicalBoundaryDirectionLp_value_ae D hp hp2 χ hχ hχc Φ
  have h₂ := physicalBoundaryDirectionLp_value_ae D hp hp2 η hη hηc Φ
  rw [hCut] at h₁
  exact h₁.trans h₂.symm

theorem real_boundary_form_polarization
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Q : B →L[ℝ] StrongDual ℝ B) (hSym : ∀ x y,Q x y=Q y x) (x y : B) :
    Q x y=(Q (x+y) (x+y)-Q (x-y) (x-y))/4 := by
  simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  rw [hSym y x]
  ring

theorem real_boundary_form_bound
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Q : B →L[ℝ] StrongDual ℝ B) (x y : B) :
    |Q x y| ≤ (‖Q‖₊ : ℝ)*‖x‖*‖y‖ := by
  calc
    _ = ‖Q x y‖ := (Real.norm_eq_abs _).symm
    _  ≤  ‖Q x‖*‖y‖ := (Q x).le_opNorm y
    _  ≤  (‖Q‖*‖x‖)*‖y‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm x) (norm_nonneg _)
    _ = _ := rfl

 theorem exists_real_boundary_form_bound
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Q : B →L[ℝ] StrongDual ℝ B) :
    ∃ C : NNReal, ∀ x y : B, |Q x y| ≤ (C : ℝ)*‖x‖*‖y‖ :=
  ⟨‖Q‖₊,real_boundary_form_bound Q⟩
theorem exists_singular_patch_H10_second_variation
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p) (hp2 : p<2)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (F : BoundaryData D p) (hF : geometricTrace D hu.2.1=boundaryValue D F)
    (O : Set (Space (m+1))) (hO : IsOpen O) (δ : ℝ) (hδ : 0<δ)
    (hReg : ∀ x∈(D.carrier : Set (Space (m+1))) ∩ O,δ ≤ ‖a x‖)
    (η : Space (m+1) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηO : tsupport η ∩ frontier (D.carrier : Set (Space (m+1))) ⊆ O) :
    ∃ (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ O ∧ EqOn χ η (frontier (D.carrier : Set (Space (m+1)))) ∧
      physicalBoundaryCutoff D χ hχ hχc=physicalBoundaryCutoff D η hη hηc ∧
      let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc
      (∀ Φ Ψ,Q Φ Ψ=Q Ψ Φ) ∧ (∀ Φ,0 ≤ Q Φ Φ) ∧
      (∀ Φ Ψ,Q Φ Ψ=(Q (Φ+Ψ) (Φ+Ψ)-Q (Φ-Ψ) (Φ-Ψ))/4) ∧
      (∃ B : NNReal,∀ Φ Ψ,|Q Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
      ∀ Φ : BoundaryData D 2,
        Tendsto (fun t : ℝ => (2/t^2)*
          (nonlinearBoundaryEnergy D hn hp γ hγ
              (F+t • physicalBoundaryDirectionLp D hp hp2 η hη hηc Φ)-
            nonlinearBoundaryEnergy D hn hp γ hγ F-
            t*nonlinearDN D hn hp γ hγ F (physicalBoundaryDirectionLp D hp hp2 η hη hηc Φ)))
          (𝓝[≠] 0) (𝓝 (Q Φ Φ)) ∧
        let G : Lp (Space (m+1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m+1)))) := physicalCutoffGradientLp D hp2 χ hχ hχc Φ
        ∃ W : H¹₀((D.carrier : Set (Space (m+1)))),
          singularH10Admissible (p := p) D γ a 0 W ∧
          singularH10Cost D γ a G W=Q Φ Φ ∧
          (∀ Y : H¹₀((D.carrier : Set (Space (m+1)))),
            singularH10Admissible (p := p) D γ a 0 Y →
              Q Φ Φ ≤ singularH10Cost D γ a G Y) ∧
          ∀ Ψ : BoundaryData D 2,
            Integrable (fun x => ⟪G x+wkpGradientCLM W.val x,
              fluxDerivative p (γ x) (a x)
                (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc Ψ) x)⟫_ℝ)
              (domainMeasure D.carrier) ∧
            Q Φ Ψ=∫ x,⟪G x+wkpGradientCLM W.val x,
              fluxDerivative p (γ x) (a x)
                (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc Ψ) x)⟫_ℝ
              ∂domainMeasure D.carrier := by
  let _ := D.geometricAtlas
  let _ := D.domainMeasure_finite
  obtain ⟨χ,hχ,hχc,hχO,hEq,hWindow,hCut⟩ :=
    exists_regular_collar_extension_of_ambient_cutoff D O hO η hη hηc hηO a δ hReg
  let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc
  have hSym : ∀ Φ Ψ,Q Φ Ψ=Q Ψ Φ := singularPhysicalDNForm_symmetric D hp hp2 hγ hu δ hδ χ hχ hχc
  have hPos : ∀ Φ,0 ≤ Q Φ Φ := by
    intro Φ
    dsimp only [Q,singularPhysicalDNForm,regularPhysicalBoundaryForm,HilbertBoundary.projectedBoundaryForm]
    rw [HilbertBoundary.boundaryForm_self]
    exact sq_nonneg _
  refine ⟨χ,hχ,hχc,hχO,hEq,hCut,hSym,hPos,
    real_boundary_form_polarization Q hSym,exists_real_boundary_form_bound Q,?_⟩
  intro Φ
  have hLimit := tendsto_physical_singularDN_energy_second_variation_ae D hn hp hp2
    hγ hu F hF δ hδ χ hχ hχc hWindow Φ
  rw [physicalBoundaryDirectionLp_eq_of_physical_cutoff_eq D hp hp2 χ η hχ hη hχc hηc hCut Φ] at hLimit
  refine ⟨hLimit,?_⟩
  let G : Lp (Space (m+1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m+1)))) := physicalCutoffGradientLp D hp2 χ hχ hχc Φ
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let hNonneg := (smoothWeight_positive_ae_for_variation D hγ).mono (fun _ hx => hx.le)
  have hLower : ∀ᵐ x ∂domainMeasure D.carrier,b.lower ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.weight_lower_point x hx
  have hBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ b.radius := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact b.field_upper_point x hx
  have hG : SingularRecovery.IsAdmissible γ a G
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) :=
    zero_admissible_physicalCutoffGradient_ae D hp hp2 (coefficientBound D hγ) δ
      (coefficientBound_nonneg D hγ) hδ γ a hγ.aestronglyMeasurable
      hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
      χ hχ hχc hWindow Φ
  obtain ⟨V,hV,hMin,hCon⟩ := exists_regularPhysical_conormal_minimizer_ae D hp hp2
    b.lower (coefficientBound D hγ) δ b.lower_pos (coefficientBound_nonneg D hγ) hδ
    γ a hγ.aestronglyMeasurable hLower (coefficientBound_upper D hγ) hu.2.1.gradient_memLp
    χ hχ hχc hWindow Φ
  obtain ⟨hv2,hvz⟩ := singular_admissible_memW12_hasZeroTrace D hp hp2 b.lower b.radius
    b.lower_pos b.radius_pos γ a hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable
    hLower hBound G hG V hV
  obtain ⟨W,hWvalue,hWgrad⟩ := exists_H10_of_memW12_hasZeroTrace D hv2 hvz
  have hCor := singularH10_graph_correspondence D γ a G W V hWgrad.symm
  have hVz : SingularRecovery.IsAdmissible γ a 0 V := by
    simpa only [sub_self,sub_zero] using SingularRecovery.isAdmissible_sub hp γ a
      hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg G G V 0 hV hG
  have hZero := (singularH10_graph_correspondence D γ a 0 W V hWgrad.symm).1.mpr hVz
  have hSelf : Q Φ Φ=SingularRecovery.reducedQuadraticCost γ a G := by
    exact regularPhysicalBoundaryForm_self_eq_minimum_ae D hp hp2 (coefficientBound D hγ) δ
      (coefficientBound_nonneg D hγ) hδ γ a hγ.aestronglyMeasurable
      hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
      χ hχ hχc b.lower b.lower_pos hLower hu.2.1.gradient_memLp hWindow Φ
  refine ⟨W,hZero,hCor.2.trans (hMin.trans hSelf.symm),?_,?_⟩
  · intro Y hY
    obtain ⟨VY,hYvalue,hYgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le Y
    have hY0 := (singularH10_graph_correspondence D γ a 0 Y VY hYgrad).1.mp hY
    have hYtotal : SingularRecovery.IsAdmissible γ a G VY := by
      simpa only [add_zero,zero_add] using SingularRecovery.isAdmissible_add hp γ a
        hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg G 0 0 VY hG hY0
    calc
      Q Φ Φ=SingularRecovery.reducedQuadraticCost γ a G := hSelf
      _  ≤  SingularRecovery.quadraticCost γ a G VY :=
        SingularRecovery.reducedQuadraticCost_le hp γ a hNonneg G VY hYtotal
      _ = singularH10Cost D γ a G Y :=
        (singularH10_graph_correspondence D γ a G Y VY hYgrad).2.symm
  · intro Ψ
    obtain ⟨hInt,hVal⟩ := hCon Ψ
    have hSum : (fun x => (G+DirichletGraph.vectorGradient V) x) =ᵐ[domainMeasure D.carrier]
        (fun x => G x+wkpGradientCLM W.val x) := by
      filter_upwards [Lp.coeFn_add G (DirichletGraph.vectorGradient V),hWgrad] with x hx hgx
      exact hx.trans (congrArg (fun z => G x+z) hgx.symm)
    have hAE := hSum.mono (fun x hx => congrArg
      (fun z => ⟪z,fluxDerivative p (γ x) (a x)
        (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc Ψ) x)⟫_ℝ) hx)
    exact ⟨hInt.congr hAE,hVal.trans (integral_congr_ae hAE)⟩

end WeightedCalderon.WeakProblem
