module

public import GaugeCoordinates
public import ConductivityGreenIdentity
public import LinearizedMetricOperator

/-!
# Actual smooth positive operator fields as conductivity metrics

The coordinate matrix, SPD proof and literal gradient-flux/divergence
identification are constructed from the true continuous linear maps. This
is a reusable algebra/calculus bridge and supplies no elliptic equation
or unique-continuation certificate. Author: Codex AI;
reuses the recorded OpenAICalderon coordinate calculus, PDEAtlas actual
gradient coordinates, and pinned Mathlib inner-product/matrix proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Gradient Matrix

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem coordinateMatrix_posDef_of_inner (M : Space n →L[ℝ] Space n)
    (hSym : ∀ v w : Space n, ⟪v,M w⟫_ℝ = ⟪w,M v⟫_ℝ)
    (hPos : ∀ v : Space n, v ≠ 0 → 0 < ⟪v,M v⟫_ℝ) :
    (CalderonN.coordinateMatrix M).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    have he := hSym (CalderonN.axis i) (CalderonN.axis j)
    simpa [CalderonN.axis,CalderonN.coordinateMatrix_apply,
      EuclideanSpace.inner_single_left] using he.symm
  · intro ξ hξ
    let v : Space n := WithLp.toLp 2 ξ
    have hv : v ≠ 0 := by
      intro hz
      exact hξ (congrArg WithLp.ofLp hz)
    have he : dotProduct ξ (CalderonN.coordinateMatrix M *ᵥ ξ) = ⟪v,M v⟫_ℝ := by
      have hm := CalderonN.coordinateMatrix_mulVec M v
      change dotProduct (fun j ↦ v j) (CalderonN.coordinateMatrix M *ᵥ (fun j ↦ v j)) = _
      rw [hm]
      simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      exact dotProduct_comm _ _
    exact (hPos v hv).trans_eq he.symm

theorem coordinateMatrixField_contDiffOn (U : Set (Space n))
    (M : Space n → Space n →L[ℝ] Space n) (hM : ContDiffOn ℝ ∞ M U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ CalderonN.coordinateMatrix (M x) i j) U := by
  simp only [CalderonN.coordinateMatrix_apply]
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn (hM.clm_apply contDiffOn_const)

theorem conductivityFlux_coordinateMatrix (M : Space n → Space n →L[ℝ] Space n)
    (f : Space n → ℝ) (x : Space n) (i : Fin n) :
    conductivityFlux (fun y ↦ CalderonN.coordinateMatrix (M y)) f x i = M x (gradient f x) i := by
  rw [NonlinearRegularity.clm_apply_eq_matrix_sum]
  unfold conductivityFlux
  apply Finset.sum_congr rfl
  intro j hj
  rw [PDE.gradient_apply_eq_partialDeriv]
  dsimp only
  rw [CalderonN.coordinateMatrix_apply]
  rfl

theorem conductivityDivergence_coordinateMatrix (M : Space n → Space n →L[ℝ] Space n)
    (f : Space n → ℝ) (x : Space n) :
    conductivityDivergence (fun y ↦ CalderonN.coordinateMatrix (M y)) f x =
      CalderonN.coordinateFluxDivergence (fun y ↦ M y (gradient f y)) x := by
  unfold conductivityDivergence CalderonN.coordinateFluxDivergence
  simp_rw [conductivityFlux_coordinateMatrix]

theorem harmonic_of_smooth_positive_map_divergence (hn : 2 < n)
    (U : Set (Space n)) (hU : IsOpen U)
    (M : Space n → Space n →L[ℝ] Space n) (hM : ContDiffOn ℝ ∞ M U)
    (hSym : ∀ x ∈ U, ∀ v w : Space n, ⟪v,M x w⟫_ℝ = ⟪w,M x v⟫_ℝ)
    (hPos : ∀ x ∈ U, ∀ v : Space n, v ≠ 0 → 0 < ⟪v,M x v⟫_ℝ)
    (f : Space n → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hDiv : ∀ x ∈ U, CalderonN.coordinateFluxDivergence (fun y ↦ M y (gradient f y)) x = 0) :
    CalderonN.SmoothMetric U (conductivityMetricField (fun x ↦ CalderonN.coordinateMatrix (M x))) ∧
      CalderonN.Harmonic U (conductivityMetricField (fun x ↦ CalderonN.coordinateMatrix (M x))) f := by
  have hA := coordinateMatrixField_contDiffOn U M hM
  have hP (x : Space n) (hx : x ∈ U) := coordinateMatrix_posDef_of_inner (M x) (hSym x hx) (hPos x hx)
  refine ⟨smoothMetric_conductivity _ hA hP,?_⟩
  apply (harmonic_iff_conductivityDivergence_zero hn hU _ hA hP f hf).mpr
  intro x hx
  rw [conductivityDivergence_coordinateMatrix]
  exact hDiv x hx

end WeightedCalderon.ConductivityMetric
