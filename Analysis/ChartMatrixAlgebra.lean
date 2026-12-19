module

public import ChartMeasurableMatrix
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-! Exact genuine Piola matrix algebra for measurable physical matrices.
The adjoint-coordinate proof is reused from the local hcoord proof of
PDEAtlas Team's Apache-2.0 inner_adjoint_eq_sum_coordinates in
PDE/Spaces/Sobolev/Calculus/Pullback/Divergence/Piola.lean at the pinned
5667695a5658fd715b2b0066e961f33fe056b258. Actual finite sums identify the
constructed matrix with the chart derivative acting on B times the actual
adjoint gradient, and identify its quadratic form/symmetry. No derivative
of B, matrix regularity, ellipticity or cancellation certificate is assumed.
New proof assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_adjointMap_coordinate {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    T.adjoint v i=∑ j : Fin n,v j*(T (EuclideanSpace.single i 1)) j := by
  rw [← EuclideanSpace.inner_basisFun_real (i := i) (x := T.adjoint v)]
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,EuclideanSpace.basisFun_apply,RCLike.inner_apply,conj_trivial,mul_comm]

 theorem physicalPiolaMatrix_mul_vector {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j : Fin n,physicalPiolaMatrix e B y i j*v j)=
      |(fderiv ℝ (fun z => e.symm z) y).det| *
        (fderiv ℝ (fun x => e x) (e.symm y)
          (WithLp.toLp 2 (fun r : Fin n => ∑ s : Fin n,
            B r s (e.symm y)*(chartGradientMap e y v) s))) i := by
  let T := fderiv ℝ (fun x => e x) (e.symm y)
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun r : Fin n => ∑ s : Fin n,
    B r s (e.symm y)*(T.adjoint v) s)
  have hT := actual_linearMap_coordinate T q i
  change T q i=∑ r : Fin n,(∑ s : Fin n,B r s (e.symm y)*(T.adjoint v) s)*
    (T (EuclideanSpace.single r 1)) i at hT
  change (∑ j : Fin n,physicalPiolaMatrix e B y i j*v j)=
    |(fderiv ℝ (fun z => e.symm z) y).det| *(T q) i
  rw [hT]
  change (∑ j : Fin n,(|(fderiv ℝ (fun z => e.symm z) y).det| *
      ∑ r : Fin n,∑ s : Fin n,(T (EuclideanSpace.single r 1)) i*B r s (e.symm y)*
        (T (EuclideanSpace.single s 1)) j)*v j)=_
  simp only [actual_adjointMap_coordinate,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro j hj
  ring

 theorem physicalPiolaMatrix_symmetric {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y : EuclideanSpace ℝ (Fin n))
    (hB : ∀ r s : Fin n,B r s (e.symm y)=B s r (e.symm y)) (i j : Fin n) :
    physicalPiolaMatrix e B y i j=physicalPiolaMatrix e B y j i := by
  unfold physicalPiolaMatrix
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  rw [hB s r]
  ring

 theorem physicalPiolaMatrix_quadratic {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,∑ j : Fin n,physicalPiolaMatrix e B y i j*v j*v i)=
      |(fderiv ℝ (fun z => e.symm z) y).det| *
        ∑ r : Fin n,∑ s : Fin n,B r s (e.symm y)*
          (chartGradientMap e y v) s*(chartGradientMap e y v) r := by
  let T := fderiv ℝ (fun x => e x) (e.symm y)
  let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun r : Fin n => ∑ s : Fin n,
    B r s (e.symm y)*(T.adjoint v) s)
  have hvec (i : Fin n) : (∑ j : Fin n,physicalPiolaMatrix e B y i j*v j)=
      |(fderiv ℝ (fun z => e.symm z) y).det| *(T q) i :=
    physicalPiolaMatrix_mul_vector e B y v i
  calc
    _ = ∑ i : Fin n,(∑ j : Fin n,physicalPiolaMatrix e B y i j*v j)*v i := by
      simp only [Finset.sum_mul]
    _ = |(fderiv ℝ (fun z => e.symm z) y).det| *∑ i : Fin n,(T q) i*v i := by
      simp_rw [hvec]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = |(fderiv ℝ (fun z => e.symm z) y).det| *⟪T q,v⟫_ℝ := by
      rw [EuclideanSpace.real_inner_eq_sum]
    _ = |(fderiv ℝ (fun z => e.symm z) y).det| *⟪q,T.adjoint v⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
      rw [EuclideanSpace.real_inner_eq_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      change (∑ s : Fin n,B r s (e.symm y)*(T.adjoint v) s)*(T.adjoint v) r=
        ∑ s : Fin n,B r s (e.symm y)*(T.adjoint v) s*(T.adjoint v) r
      rw [Finset.sum_mul]

end WeightedCalderon.CriticalRegularity
