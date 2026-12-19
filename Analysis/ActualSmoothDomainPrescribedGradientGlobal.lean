module
public import ActualSmoothDomainPrescribedGradientPhysicalPatch
public import ActualSmoothDomainPrescribedGradientInteriorPatch
public import ActualSmoothDomainPrescribedGradientDomainCoefficients
public import ActualSmoothDomainPrescribedGradientCompactAssembly
public import ActualSharpFlatAdmissibleExponent
public import ActualSmoothDomainGlobalSPDModel
import Mathlib.Tactic
/-! Original smooth-domain divergence-form data give a SAME prescribed-exponent
weak gradient on the ENTIRE true closed domain. The global SPD model, numerical
Sobolev exponent, smooth finite atlas, all local chart/interior readings and
finite partition assembly are CONSTRUCTED. No chart PDE, gradient bound,
Holder field, model, trace or regularity certificate is supplied.
The original state and weak derivative classes are exactly retained.
Attributed Mathlib/PDEAtlas and accepted sharp local proofs reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal ContDiff Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_closed_gradient_prescribed_exponent
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosed : closure (D.carrier : Set (Space (m+1)))⊆O)
    (a : CalderonN.MetricField (m+1)) (ha : CalderonN.SmoothMetric O a)
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => a x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (F : Fin (m+1) → DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Fin (m+1) → Space (m+1) → ℝ)
    (hF : ∀ i,(F i : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f i)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : ∀ i,HolderOnWith M γ (f i) (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (C : ℝ≥0) (G : Fin (m+1) → Space (m+1) → ℝ),
      (∀ i,ContinuousOn (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i,HolderOnWith C γ (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      ∀ i,G i =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))] derivCoordCLM i U := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨V,g,hV,hKV,hVO,hg,hgEq,hBg⟩ :=
    exists_actual_smooth_domain_global_SPD_model D O hO hClosed a ha B hB
  obtain ⟨q,hq2,hq⟩ := exists_actual_sharp_flat_admissible_q m
  obtain ⟨α,Λ,KC,hα,hΛ,hCoeff,hCap,hEll⟩ :=
    exists_actual_smooth_domain_coefficient_holder_budgets D g hg γ hγ1.le
  obtain ⟨A,hA,hAi⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  have hNegF (i : Fin (m+1)) :
      ((-F i : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => -f i x := by
    filter_upwards [Lp.coeFn_neg (F i),hF i] with x hn hfx
    exact hn.trans (congrArg Neg.neg hfx)
  have hNegHolder (i : Fin (m+1)) :
      HolderOnWith M γ (fun x => -f i x)
        (closure (D.carrier : Set (Space (m+1)))) := by
    intro x hx y hy
    simpa only [edist_neg_neg] using hf i x hx y hy
  have hWeakNeg : ∀ Z : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U Z=
        -(∑ i,⟪-F i,derivCoordCLM i Z⟫_ℝ) := by
    intro Z
    simpa only [inner_neg_left,Finset.sum_neg_distrib,neg_neg] using hWeak Z
  have hLocal : ∀ P∈closure (D.carrier : Set (Space (m+1))),
      ∃ (r : ℝ) (C : ℝ≥0) (G : Fin (m+1) → Space (m+1) → ℝ),
        0<r ∧
        (∀ i,HolderOnWith C γ (G i)
          (closure (D.carrier : Set (Space (m+1)))∩closedBall P r)) ∧
        ∀ i,G i =ᵐ[volume.restrict
          ((D.carrier : Set (Space (m+1)))∩ball P r)] derivCoordCLM i U := by
    intro P hP
    by_cases hPD : P∈(D.carrier : Set (Space (m+1)))
    · obtain ⟨r,C,G,hr,hRoom,hCont,hHolder,hRead⟩ :=
        exists_actual_interior_patch_prescribed_gradient hq2 hq hα hΛ hγ0 hγ1
          D.carrier.isOpen B (fun i j x => g x i j) hCoeff hBg hCap hEll
          (U : H1SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) F f
          (fun i => (hf i).mono subset_closure) hF hWeak P hPD
      refine ⟨r,C,G,hr,fun i => (hHolder i).mono inter_subset_right,?_⟩
      intro i
      exact (hRead i).filter_mono (ae_mono (domainMeasure_le inter_subset_right))
    · have hPFront : P∈frontier (D.carrier : Set (Space (m+1))) := by
        rw [D.carrier.isOpen.frontier_eq]
        exact ⟨hP,hPD⟩
      obtain ⟨j,hj⟩ := Trace.C1.exists_chart_source_of_mem_frontier
        (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))) hPFront
      obtain ⟨r,C,G,hr,hRoom,hCont,hHolder,hRead⟩ :=
        exists_actual_physical_boundary_patch_prescribed_gradient D hq2 hq A j
          (hA j) (hAi j) P hPFront hj g hg B hBg U (fun i => -F i)
          (fun i x => -f i x) hNegF hγ0 hγ1 hNegHolder hWeakNeg
      exact ⟨r,C,G,hr,hHolder,hRead⟩
  exact exists_actual_holder_reading_on_compact_of_pointwise_local_readings
    (D.carrier : Set (Space (m+1))) (closure (D.carrier : Set (Space (m+1))))
    D.carrier.isOpen D.bounded.isCompact_closure subset_closure
    (fun i => (derivCoordCLM i U : Space (m+1) → ℝ)) hγ0 hγ1.le hLocal

end WeightedCalderon.CriticalRegularity
