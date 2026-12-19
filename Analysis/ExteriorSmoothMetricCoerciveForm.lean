module
public import ExteriorContinuousMatrixForm
public import Proof.CalderonN.MetricDivergence
import Mathlib.Tactic
/-! A genuine global smooth SPD metric and the proved WHOLE
partial-Dirichlet Poincare bound construct the literal native
divergence matrix coefficients and their actual coercive form.
No coefficient realization or ellipticity/coercivity certificate
is supplied. Codex AI; attributed compact
positive-matrix bounds, native L-infinity realization and actual
metric divergence positivity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.DistributionRegularity WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]

theorem exists_actual_smooth_metric_coercive_exterior_form
    (O : Opens (X (m+1))) (hOb : Bornology.IsBounded (O : Set (X (m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (X (m+1)))]
    (S : Set (X (m+1))) (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (hP : ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O S,
      ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) (O : Set (X (m+1))))‖) :
    ∃ A : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (X (m+1))),
      (∀ i j,(A i j : X (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (X (m+1)))]
          (fun x => divergenceCoeff g x i j)) ∧
      AESymmetricCoefficient A ∧ IsCoercive (exteriorMatrixForm O S A) := by
  let a : X (m+1)→Mat (m+1) := fun x i j => divergenceCoeff g x i j
  have ha : Continuous a := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hEntry : ContDiff ℝ ∞ (fun x => divergenceCoeff g x i j) := by
      simpa only [contDiffOn_univ] using (contDiffOn_divergenceCoeff hg i j)
    exact hEntry.continuous
  have hPos : ∀ x∈closure (O : Set (X (m+1))),(a x).PosDef :=
    fun x _ => divergenceMatrix_posDef g x (hg.2 x (mem_univ _))
  obtain ⟨lo,hi,he,hSym,hCoercive,_hIntegral⟩ :=
    exists_coercive_exterior_form_of_compactSPD O hOb S a ha hPos hP
  refine ⟨genericMatrixEntryLp O ha he,?_,hSym,hCoercive⟩
  intro i j
  exact genericMatrixEntryLp_ae O ha he i j

end WeightedCalderon.PhysicalExterior
