module

public import CappedChartJointLocalization
public import UniformJointFluxWindow

/-! True weighted capped Piola flux without subtracting a datum gradient.
The smooth datum is represented by its actual H2 scalar graph instead.
The joint map now fixes state zero at EVERY position, including outside
the physical chart, so its zero-preserving compact localization needs no
constant-flux correction in the weak equation. A SINGLE open position
window precedes all caps, smooth weights and state radii. All actual
Frechet derivatives agree on the open state ball. Fixed-cap Lipschitz
constants are not advertised as regularization-uniform bounds.
Reuse attributed actual weighted chart C1 calculus and true uniform
compact-localization window. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def cappedUnshiftedChartFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
  chartDatumFlux E (cappedRegularizedFlux p 1 ε L) (fun _ => 0) (fun x => Real.exp (b x))

theorem cappedUnshiftedChartFlux_zero {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cappedUnshiftedChartFlux E p ε L b (y,0)=0 := by
  have hzero : (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0=0 := by
    simp only [cappedRegularizedFlux,smul_zero]
  simp only [cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,
    map_zero,zero_add,hzero,smul_zero]

theorem exists_actual_uniform_capped_chart_flux_localization {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKE : K ⊆ E.target) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)),IsOpen V ∧ K ⊆ V ∧ V ⊆ E.target ∧
      ∀ p ε L : ℝ,0 < ε → 0 < L →
        ∀ b : EuclideanSpace ℝ (Fin n) → ℝ,ContDiff ℝ ∞ b → ∀ R : ℝ,
          ∃ (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            (C : ℝ≥0),ContDiff ℝ 1 J ∧ HasCompactSupport J ∧ LipschitzWith C J ∧ J 0=0 ∧
              (∀ y ∈ V,∀ z : EuclideanSpace ℝ (Fin n),‖z‖ ≤ R →
                J (y,z)=cappedUnshiftedChartFlux E p ε L b (y,z)) ∧
              (∀ y ∈ V,∀ z : EuclideanSpace ℝ (Fin n),‖z‖ < R →
                fderiv ℝ J (y,z)=fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z)) := by
  obtain ⟨V,hV,hKV,hVE,hBuild⟩ :=
    exists_actual_uniform_joint_flux_localization_window
      (G := EuclideanSpace ℝ (Fin n)) (H := EuclideanSpace ℝ (Fin n))
      K E.target hK E.open_target hKE
  refine ⟨V,hV,hKV,hVE,?_⟩
  intro p ε L hε hL b hb R
  have hT : ContDiffOn ℝ 1 (cappedUnshiftedChartFlux E p ε L b)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)) contDiff_const
      (fun x => Real.exp (b x)) (hb.exp.of_le (by simp))
  obtain ⟨J,C,hJ,hJc,hLip,hJ0,heq,hderiv⟩ := hBuild _ hT R
  refine ⟨J,C,hJ,hJc,hLip,hJ0,?_,hderiv⟩
  intro y hy z hz
  simpa only [cappedUnshiftedChartFlux_zero,sub_zero] using heq y hy z hz

end WeightedCalderon.CriticalRegularity
