module

public import GenericFixedBallSource
public import UniformLocalSource

/-! True L-infinity coordinate classes of a general continuous uniformly
elliptic matrix. Every entry bound and the native AE coercivity inequality
are derived from its actual matrix inequalities, so the existing genuine
matrixDirichletSource can be used without a supplied realization certificate.
AI-author Codex AI; pinned Tau Ceti/Mathlib/PDEAtlas
coefficient definitions and inequalities are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Matrix.Norms.Elementwise
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem genericMatrixEntry_bound
    (Ω : Opens E) {a : E → Matrix (Fin n) (Fin n) ℝ} {lo hi : ℝ}
    (he : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E) a lo hi)
    (i j : Fin n) {x : E} (hx : x ∈ Ω) : ‖a x i j‖ ≤ hi := by
  have h := he.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [dotProduct,Matrix.mulVec] using h

 theorem genericMatrixEntry_memLp
    (Ω : Opens E) {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : Continuous a)
    {lo hi : ℝ} (he : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E) a lo hi)
    (i j : Fin n) :
    MemLp (fun x => a x i j) ∞ (SobolevSpace.domainMeasure n (Ω : Set E)) := by
  apply memLp_top_of_bound
    (((continuous_apply j).comp ((continuous_apply i).comp ha)).aestronglyMeasurable) hi
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact genericMatrixEntry_bound Ω he i j hx

def genericMatrixEntryLp
    (Ω : Opens E) {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : Continuous a)
    {lo hi : ℝ} (he : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E) a lo hi)
    (i j : Fin n) : DerivLp n ∞ (Ω : Set E) :=
  (genericMatrixEntry_memLp Ω ha he i j).toLp (fun x => a x i j)

 theorem genericMatrixEntryLp_ae
    (Ω : Opens E) {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : Continuous a)
    {lo hi : ℝ} (he : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E) a lo hi)
    (i j : Fin n) :
    (genericMatrixEntryLp Ω ha he i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] fun x => a x i j :=
  (genericMatrixEntry_memLp Ω ha he i j).coeFn_toLp

 theorem genericMatrixEntryLp_elliptic
    (Ω : Opens E) {a : E → Matrix (Fin n) (Fin n) ℝ} (ha : Continuous a)
    {lo hi : ℝ} (he : TauCeti.PDE.UniformlyEllipticOn (Ω : Set E) a lo hi) :
    AEUniformlyElliptic (genericMatrixEntryLp Ω ha he) lo := by
  refine ⟨he.pos,?_⟩
  have hrep : ∀ᵐ x ∂SobolevSpace.domainMeasure n (Ω : Set E), ∀ i j,
      genericMatrixEntryLp Ω ha he i j x = a x i j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => genericMatrixEntryLp_ae Ω ha he i j))
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,hrep] with x hx hr
  intro ξ
  have h := he.lower_bound hx (WithLp.toLp 2 ξ)
  simp only [hr]
  have hnorm : ‖(WithLp.toLp 2 ξ : E)‖ ^ 2 = ∑ i, ξ i * ξ i := by
    simpa only [PiLp.toLp_apply,pow_two] using
      (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ξ : E))
  have hquad : (a x).toQuadraticForm' (WithLp.toLp 2 ξ) =
      ∑ i, ∑ j, a x i j * ξ j * ξ i := by
    simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply',dotProduct,
      Matrix.mulVec,PiLp.toLp_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hnorm,hquad] at h
  exact h


end WeightedCalderon.DistributionRegularity
end
