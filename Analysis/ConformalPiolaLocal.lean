module

public import ConformalPiola
public import LinearizedMetricOperator

/-!
# Genuine local coordinate rows and the actual scalar Piola equations

True Frechet gradients are identified with the adjoint Jacobian rows and
with the gradients of coordinate displacements. The globally stated Piola
proof is localized using an actual compact representative of the smooth
map germ. Author: Codex AI; reuses the recorded
Mathlib/PDEAtlas gradient calculus and attributed Piola/local-extension
proofs. No n-harmonicity or gradient identity is assumed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem gradient_coordinate (j : Fin n) (x : Space n) :
    gradient (fun y : Space n ↦ y j) x = CalderonN.axis j := by
  ext i
  rw [PDE.gradient_apply_eq_partialDeriv]
  change fderiv ℝ (fun y : Space n ↦ y j) x (CalderonN.axis i) = CalderonN.axis j i
  have hd : fderiv ℝ (fun y : Space n ↦ y j) x = EuclideanSpace.proj (𝕜 := ℝ) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv
  rw [hd]
  simp [CalderonN.axis,eq_comm]

theorem gradient_coordinate_comp (F : Space n → Space n) (x : Space n) (j : Fin n)
    (hF : DifferentiableAt ℝ F x) :
    gradient (fun y ↦ F y j) x = coordinateRow F j x := by
  have he := Profile.gradient_comp_fderiv_adjoint F (fun y : Space n ↦ y j) x hF
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  rw [gradient_coordinate] at he
  exact he

theorem gradient_coordinate_displacement (F : Space n → Space n) (x : Space n) (j : Fin n)
    (hF : DifferentiableAt ℝ F x) :
    gradient (fun y ↦ F y j - y j) x = coordinateRow F j x - CalderonN.axis j := by
  ext i
  rw [PDE.gradient_apply_eq_partialDeriv]
  change fderiv ℝ (fun y : Space n ↦ F y j-y j) x (CalderonN.axis i) = _
  have hFj : HasFDerivAt (fun y : Space n ↦ F y j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ ((fun y : Space n ↦ F y j) - (EuclideanSpace.proj (𝕜 := ℝ) j : Space n → ℝ))
    x (CalderonN.axis i) = _
  rw [(hFj.sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv]
  rw [PiLp.sub_apply,coordinateRow_apply]
  change ((fderiv ℝ F x) (CalderonN.axis i)) j - CalderonN.axis i j =
    ((fderiv ℝ F x) (CalderonN.axis i)) j - CalderonN.axis j i
  simp [CalderonN.axis,eq_comm]

theorem coordinateRow_contDiffOn (U : Set (Space n)) (hU : IsOpen U)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U) (j : Fin n) :
    ContDiffOn ℝ ∞ (coordinateRow F j) U := by
  have hFj : ContDiffOn ℝ ∞ (fun x ↦ F x j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hF
  apply (NonlinearRegularity.gradient_contDiffOn_infty U hU _ hFj).congr
  intro x hx
  exact (gradient_coordinate_comp F x j ((hF.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hx))).symm

theorem coordinateJacobian_germ (F G : Space n → Space n) (x : Space n)
    (he : F =ᶠ[𝓝 x] G) :
    CalderonN.coordinateJacobian F =ᶠ[𝓝 x] CalderonN.coordinateJacobian G := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  simp only [CalderonN.coordinateJacobian,hy.fderiv_eq]

theorem coordinateRow_germ (F G : Space n → Space n) (x : Space n)
    (he : F =ᶠ[𝓝 x] G) (j : Fin n) :
    coordinateRow F j =ᶠ[𝓝 x] coordinateRow G j := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  simp only [coordinateRow,hy.fderiv_eq]

set_option maxHeartbeats 1500000 in
theorem conformal_coordinate_flux_divergence_of_contDiffOn (U : Set (Space n)) (hU : IsOpen U)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hdet : ∀ x ∈ U, 0 < (CalderonN.coordinateJacobian F x).det)
    (x : Space n) (hx : x ∈ U) (j : Fin n) :
    CalderonN.coordinateFluxDivergence (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y)) x = 0 := by
  have hF' : ContDiffOn ℝ (⊤ : ℕ∞) F U := hF
  obtain ⟨G,hG,_,hFG⟩ := hF'.exists_contDiff_compactSupport_eventuallyEq hU hx
  have hJ := coordinateJacobian_germ F G x hFG
  have hUev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp (hUev.and hJ)
  have hCG (y : Space n) (hy : y ∈ W) : ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian G y * (CalderonN.coordinateJacobian G y)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n) := by
    obtain ⟨scale,hs,hM⟩ := hconf y (hW y hy).1
    refine ⟨scale,hs,?_⟩
    rwa [← (hW y hy).2]
  have hDG (y : Space n) (hy : y ∈ W) : 0 < (CalderonN.coordinateJacobian G y).det := by
    rw [← (hW y hy).2]
    exact hdet y (hW y hy).1
  have hflux : (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y)) =ᶠ[𝓝 x]
      (fun y ↦ flux (n : ℝ) 1 (coordinateRow G j y)) :=
    (coordinateRow_germ F G x hFG j).mono (fun y hy ↦ congrArg (flux (n : ℝ) 1) hy)
  exact (CalderonN.coordinateFluxDivergence_congr_germ hflux).trans
    (conformal_coordinate_flux_divergence W hWo G hG hCG hDG x hxW j)

end WeightedCalderon.ConductivityMetric
