module
public import FiniteOrderClosedHalfspaceScalarExtension
public import MatrixCoefficientExtension

/-! Genuine finite-order upper elliptic coefficient model. Actual relative
Ck entry functions on the CLOSED upper halfspace are extended by the real
finite scalar theorem. A TRUE compact scalar convex interpolation with cI
preserves ellipticity ONLY where it is required: the actual open upper
halfspace. No positivity below the face or ambient coefficient certificate
is assumed. Codex AI; attributed finite reflection and prior matrix affine
cutoff algebra (PDEAtlas/Mathlib foundations) reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Approximation WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [Fact (0<n)]

theorem exists_actual_relative_upper_elliptic_matrix_extension
    (k : ℕ) (P : ℝ^n) {R : ℝ} (hR : 0<R)
    (a : Fin n→Fin n→ℝ^n→ℝ)
    (ha : ∀ i j,ContDiffOn ℝ k (a i j)
      {x | 0≤x (PDE.Common.lastIndex (n := n))})
    (c : ℝ)
    (hLower : ∀ x∈HalfSpace.upper n∩ball P (3*R),∀ ξ : Fin n→ℝ,
      c*∑ i,(ξ i)^2≤∑ i,∑ j,a i j x*ξ j*ξ i) :
    ∃ g : Fin n→Fin n→ℝ^n→ℝ,
      (∀ i j,ContDiff ℝ k (g i j)) ∧
      (∀ i j,HasCompactSupport (fun x => g i j x-(if i=j then c else 0))) ∧
      (∀ i j,EqOn (g i j) (a i j)
        ({x | 0≤x (PDE.Common.lastIndex (n := n))}∩closedBall P R)) ∧
      ∀ x∈HalfSpace.upper n,∀ ξ : Fin n→ℝ,
        c*∑ i,(ξ i)^2≤∑ i,∑ j,g i j x*ξ j*ξ i := by
  classical
  have hExtension (i j : Fin n) :=
    exists_actual_finite_order_closed_halfspace_scalar_extension
      (PDE.Common.lastIndex (n := n)) k (a i j) (ha i j)
  choose e he hEq using hExtension
  let g : Fin n→Fin n→ℝ^n→ℝ :=
    fun i j => extendedMatrixEntry P hR e c i j
  have hg (i j : Fin n) : ContDiff ℝ k (g i j) :=
    extendedMatrixEntry_contDiff (m := (k : ℕ∞)) P hR e c
      (fun l t => (he l t).contDiffOn) i j
  refine ⟨g,hg,(fun i j => extendedMatrixEntry_compact_perturbation P hR e c i j),?_,?_⟩
  · intro i j x hx
    exact (extendedMatrixEntry_eqOn P hR e c i j hx.2).trans (hEq i j hx.1)
  · intro x hx ξ
    change c*∑ i,(ξ i)^2≤∑ i,∑ j,
      ((if i=j then c else 0)+(ballCutoff P hR) x*
        (e i j x-(if i=j then c else 0)))*ξ j*ξ i
    rw [affine_matrix_quadratic_identity]
    by_cases hχ : x∈tsupport (ballCutoff P hR).toFun
    · have hin : x∈ball P (3*R) :=
        closedBall_subset_ball (by linarith) (tsupport_ballCutoff_subset P hR hχ)
      have heq (i j : Fin n) : e i j x=a i j x := by
        apply hEq i j
        change 0≤x (PDE.Common.lastIndex (n := n))
        change 0<x (PDE.Common.lastIndex (n := n)) at hx
        exact hx.le
      simp only [heq]
      have hl := hLower x ⟨hx,hin⟩ ξ
      have hb := mul_le_mul_of_nonneg_left hl (ballCutoff_mem_Icc P x hR).1
      nlinarith only [hb]
    · have hz : (ballCutoff P hR) x=0 := image_eq_zero_of_notMem_tsupport hχ
      rw [hz]
      simp only [sub_zero,one_mul,zero_mul,add_zero,le_refl]

end WeightedCalderon.CriticalRegularity
