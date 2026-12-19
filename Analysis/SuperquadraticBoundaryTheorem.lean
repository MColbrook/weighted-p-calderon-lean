module
public import SingularPatchBoundaryTheorem
public import SuperquadraticPhysicalDNVariation
public import BoundaryJoinedBackgroundBounds

/-! Literal superquadratic weighted affine minimum and actual reduced-energy
second variation on the genuine trace spaces. All fixed-background constants
are constructed from the actual smooth positive weight and closure-continuous
gradient before every boundary direction. The theorem retains the actual
closed W01p weighted-gradient subspace and arbitrary genuine H1 lift
independence, its conormal Hilbert pairing, and every same-cutoff bounded form.
This is an auxiliary assembly toward source Theorem 2.1: original nonlinear
closure regularity and the classical scalar collar conormal reading are not
assumed proved by this file.
Author: Codex AI. Actual Hilbert projection, physical
trace, nonlinear-DN variation and background-bound proofs are reused from the
attributed earlier project sources and pinned Mathlib/PDEAtlas/EllipticPDE. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.SuperquadraticSource
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actualContinuousSourceBounds_radius_ae
    (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))) :
    ∀ᵐ x ∂domainMeasure D.carrier,
      ‖a x‖ ≤ (actualContinuousSourceBounds D p γ a hγ ha).radius := by
  filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
  exact (actualContinuousSourceBounds D p γ a hγ ha).field_upper_point x hx

variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u a)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "b" => actualContinuousSourceBounds D p γ a hγ ha
local notation "C" => coefficientBound D hγ
local notation "hC" => coefficientBound_nonneg D hγ
local notation "hLo" => smoothWeight_nonneg_ae D hγ
local notation "hHi" => coefficientBound_upper D hγ
local notation "hBound" => actualContinuousSourceBounds_radius_ae D γ a hγ ha
local notation "M" => WeightedCompletion.weightedGradientClosure (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp
local notation "T" => tensorSqrtLp (μ := volume.restrict (D.carrier : Set (Space (m+1)))) C hp hC γ a hγ.aestronglyMeasurable
  hLo hHi hu.2.1.gradient_memLp
local notation "T2" => superquadraticTensorSqrtLpTwo p C (b).radius hp.le hC
  (b).radius_pos.le γ a hγ.aestronglyMeasurable
  hu.2.1.gradient_memLp.aestronglyMeasurable hLo hHi hBound
local notation "Q" => superquadraticPhysicalBoundaryForm D hp C (b).radius hC
  (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
  hu.2.1.gradient_memLp hBound

theorem superquadratic_second_variation_affine_minimum
    (hn : 2 ≤ m+1) (F : BoundaryData D p)
    (hF : geometricTrace D hu.2.1 = boundaryValue D F) :
    let M₀ := M
    let T₀ := T
    let T₂₀ := T2
    let Q₀ : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := Q
    (∀ Φ Ψ : BoundaryData D 2, Q₀ Φ Ψ = Q₀ Ψ Φ) ∧
    (∀ Φ : BoundaryData D 2, 0 ≤ Q₀ Φ Φ) ∧
    (∀ Φ Ψ : BoundaryData D 2,
      Q₀ Φ Ψ = (Q₀ (Φ+Ψ) (Φ+Ψ)-Q₀ (Φ-Ψ) (Φ-Ψ))/4) ∧
    (∃ B : NNReal, ∀ Φ Ψ : BoundaryData D 2,
      |Q₀ Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
    (∀ Φ Ψ : BoundaryData D 2,
      ∀ U V : H¹((D.carrier : Set (Space (m+1)))),
      physicalTraceTwo D U = physicalBoundaryValueTwo D Φ →
      physicalTraceTwo D V = physicalBoundaryValueTwo D Ψ →
      Q₀ Φ Ψ = ⟪HilbertAffine.residualProjection M₀ (T₂₀ (wkpGradientCLM U)),
        T₂₀ (wkpGradientCLM V)⟫_ℝ) ∧
    ∀ H : BoundaryData D p,
      let G := boundaryGradientLifting D hu.1 H
      let r := WeightedCompletion.affineMinimizerMap C hp hC γ a
        hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp G
      Tendsto (fun t : ℝ => (2/t^2)*
        (nonlinearBoundaryEnergy D hn hu.1 γ hγ (F+t • H)-
          nonlinearBoundaryEnergy D hn hu.1 γ hγ F-
          t*nonlinearDN D hn hu.1 γ hγ F H))
        (𝓝[≠] 0)
        (𝓝 (Q₀ (physicalHigherBoundaryEmbedding D hp H)
          (physicalHigherBoundaryEmbedding D hp H))) ∧
      r-T₀ G ∈ M₀ ∧
      Q₀ (physicalHigherBoundaryEmbedding D hp H)
        (physicalHigherBoundaryEmbedding D hp H) = ‖r‖^2 ∧
      (∀ y : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))), y-T₀ G ∈ M₀ →
        Q₀ (physicalHigherBoundaryEmbedding D hp H)
          (physicalHigherBoundaryEmbedding D hp H) ≤ ‖y‖^2 ∧
        (‖y‖^2 = Q₀ (physicalHigherBoundaryEmbedding D hp H)
          (physicalHigherBoundaryEmbedding D hp H) ↔ y=r)) ∧
      ∀ U : H¹((D.carrier : Set (Space (m+1)))),
        physicalTraceTwo D U =
          physicalTraceTwo D (physicalHigherHilbertLift D hp H) →
        HilbertAffine.residualProjection M₀ (T₂₀ (wkpGradientCLM U)) = r := by
  let _ := D.geometricAtlas
  let _ := D.domainMeasure_finite
  have hSym : ∀ Φ Ψ : BoundaryData D 2, Q Φ Ψ = Q Ψ Φ :=
    superquadraticPhysicalBoundaryForm_symmetric D hp C (b).radius hC
      (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
      hu.2.1.gradient_memLp hBound
  have hPos : ∀ Φ : BoundaryData D 2, 0 ≤ Q Φ Φ := by
    intro Φ
    unfold superquadraticPhysicalBoundaryForm HilbertBoundary.projectedBoundaryForm
    rw [HilbertBoundary.boundaryForm_self]
    exact sq_nonneg _
  refine ⟨hSym,hPos,real_boundary_form_polarization Q hSym,
    exists_real_boundary_form_bound Q,?_,?_⟩
  · intro Φ Ψ U V hU hV
    exact superquadraticPhysicalBoundaryForm_extension D hp C (b).radius hC
      (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
      hu.2.1.gradient_memLp hBound Φ Ψ U V hU hV
  · intro H
    let G := boundaryGradientLifting D hu.1 H
    let r := WeightedCompletion.affineMinimizerMap C hp hC γ a
      hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp G
    have hSelf : Q (physicalHigherBoundaryEmbedding D hp H)
        (physicalHigherBoundaryEmbedding D hp H) = ‖r‖^2 :=
      superquadraticPhysicalBoundaryForm_self_higher D hp hγ hu (b).radius
        (b).radius_pos.le hBound H
    refine ⟨tendsto_physical_superquadraticDN_energy_second_variation D hn hp
      hγ hu F H hF (b).radius (b).radius_pos.le hBound,
      HilbertAffine.residualProjection_mem M (T G), hSelf, ?_, ?_⟩
    · intro y hy
      have hmin := HilbertAffine.residualProjection_minimal M (T G) y hy
      change ‖r‖ ≤ ‖y‖ ∧ (‖y‖=‖r‖ ↔ y=r) at hmin
      refine ⟨?_,?_⟩
      · rw [hSelf]
        simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg r) hmin.1
      · rw [hSelf]
        constructor
        · intro heq
          apply hmin.2.mp
          nlinarith [norm_nonneg y,norm_nonneg r]
        · rintro rfl
          rfl
    · intro U hU
      have heq := superquadratic_residualGradient_eq_of_trace_eq D hp C (b).radius hC
        (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
        hu.2.1.gradient_memLp hBound U (physicalHigherHilbertLift D hp H) hU
      have hTensor := superquadratic_tensor_higher_lift D hp C (b).radius hC
        (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
        hu.2.1.gradient_memLp hBound H
      exact heq.trans (congrArg (HilbertAffine.residualProjection M) hTensor)

theorem superquadratic_every_same_cutoff_bounded_symmetric
    (η : Space (m+1) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    let Qη := superquadraticPhysicalLocalizedForm D hp C (b).radius hC
      (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
      hu.2.1.gradient_memLp hBound η hη hηc
    (∀ Φ Ψ : BoundaryData D 2, Qη Φ Ψ = Qη Ψ Φ) ∧
    (∃ B : NNReal, ∀ Φ Ψ : BoundaryData D 2,
      |Qη Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
    ∀ Φ Ψ : BoundaryData D 2, Qη Φ Ψ =
      Q (physicalBoundaryCutoff D η hη hηc Φ)
        (physicalBoundaryCutoff D η hη hηc Ψ) := by
  let Qη : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
    superquadraticPhysicalLocalizedForm D hp C (b).radius hC
      (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
      hu.2.1.gradient_memLp hBound η hη hηc
  refine ⟨superquadraticPhysicalLocalizedForm_symmetric D hp C (b).radius hC
    (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
    hu.2.1.gradient_memLp hBound η hη hηc,
    exists_real_boundary_form_bound Qη,?_⟩
  exact superquadraticPhysicalLocalizedForm_same_boundary_cutoff D hp C (b).radius hC
    (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
    hu.2.1.gradient_memLp hBound η hη hηc

end WeightedCalderon.WeakProblem
