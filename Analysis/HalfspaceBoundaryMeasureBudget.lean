module

public import NativeReferenceBoundaryBudget
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialEmbedding
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual flat-boundary metric and radius measure budgets.
The genuine tangent embedding is isometric. True finite-dimensional
Lebesgue/Haar scaling gives the actual boundary-ball measure R^m times
the unit-ball measure, including m=0. A genuine integrable real function
supported in a finite-measure set has its actual L1 bound from its true
pointwise cap. No boundary measure or numerical integration certificate
is supplied; native-execution trust is not used.
Reuse PDEAtlas TangentialEmbedding and pinned Mathlib Haar/Bochner proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace.Trace.HalfSpace
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_flat_boundary_dist {m : ℕ}
    (x y : EuclideanSpace ℝ (Fin m)) :
    dist (joinTangentialNormal (x,0)) (joinTangentialNormal (y,0))=dist x y := by
  rw [←tangentialEmbedding_apply,←tangentialEmbedding_apply]
  exact (tangentialEmbedding (n := m)).dist_map x y

theorem euclidean_boundary_ball_real_volume {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (R : ℝ) (hR : 0<R) :
    volume.real (ball x R)=R^m*volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    have hb (z : EuclideanSpace ℝ (Fin 0)) (r : ℝ) (hr : 0<r) : ball z r=univ := by
      ext y
      simp only [mem_ball,mem_univ,iff_true]
      have hy : y=z := Subsingleton.elim _ _
      rw [hy,dist_self]
      exact hr
    rw [hb x R hR,hb 0 1 (by norm_num),pow_zero,one_mul]
  · letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    change (volume (ball x R)).toReal=
      R^m*(volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal
    rw [Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin m))) x hR.le]
    simp only [ENNReal.toReal_mul,finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hR.le m)]

theorem integral_abs_le_bound_mul_real_measure_of_support
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X→ℝ) (hf : Integrable f μ) (A : Set X) (B : ℝ)
    (hB : 0≤B) (hA : μ A<∞)
    (hbound : ∀ x∈A,|f x|≤B) (hzero : ∀ x,x∉A → f x=0) :
    (∫ x,|f x| ∂μ)≤B*μ.real A := by
  have heq := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := μ) (s := A) (f := fun x => |f x|)
    (fun x hx => by rw [hzero x hx,abs_zero])
  rw [←heq]
  have hh := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := A)
    (f := fun x => |f x|) hA (fun x hx => by
      simpa only [Real.norm_eq_abs,abs_abs] using hbound x hx)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    using hh

end WeightedCalderon.CriticalRegularity
