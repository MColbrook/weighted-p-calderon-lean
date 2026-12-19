module
public import ActualFlatLinearBoundaryAmbientScalarC1
public import ActualNativeLocalRepresentativeExtension
public import CompactPositiveMatrixEllipticity
public import GradientMoserExponent
/-! A local actual linear Dirichlet equation needs only Holder coefficients
which are pointwise positive definite on a compact window. Uniform ellipticity,
entry bounds, the admissible Sobolev exponent, and global representatives of
the SAME native classes are constructed. No PDE or scalar regularity conclusion
is supplied. Reuse: attributed Mathlib compact extrema and the independently
reviewed PDEAtlas/project flat linear boundary theorem. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_local_linear_boundary_C1_of_compact_posDef
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0∈HalfSpace.boundary (m+1))
    {R : ℝ} (hR : 0<R)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hBall : nativeClosedUpperBall P0 (4*R)⊆K)
    {CA CF β : ℝ≥0} (hβ0 : 0<β) (hβ1 : β<1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith CA β (A i j) K)
    (hPos : ∀ y∈K,Matrix.PosDef (fun i j => A i j y))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (hArep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] A i j)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ i,(F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] f i)
    (hf : ∀ i,HolderOnWith CF β (f i) K)
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (r : ℝ) (η C : ℝ≥0)
      (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0<r ∧ r≤R/4096 ∧ 0<η ∧ η<1 ∧
      ContDiff ℝ 1 v ∧ HolderWith C η (fderiv ℝ v) ∧
      (∀ x∈HalfSpace.boundary (m+1)∩closedBall P0 r,v x=0) ∧
      (v =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P0 r)]
        wkpBaseCoordinateCLM (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ x∈HalfSpace.upper (m+1)∩ball P0 r,
        HasFDerivAt v (innerSL ℝ (WithLp.toLp 2 (fun i => G i x))) x := by
  classical
  let M (y : EuclideanSpace ℝ (Fin (m+1))) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    fun i j => A i j y
  have hMc : ContinuousOn M K := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hA i j).continuousOn hβ0
  obtain ⟨lo,hi,hEll⟩ :=
    WeightedCalderon.DistributionRegularity.exists_uniformlyEllipticOn_of_compact_posDef
      K hK M hMc hPos
  have hHi : 0≤hi := hEll.pos.le.trans hEll.2.1
  have hBound : ∀ y∈K,∀ i j,‖A i j y‖≤hi := by
    intro y hy i j
    have hh := hEll.upper_bound hy (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simpa [M,dotProduct,Matrix.mulVec] using hh
  have hLower : ∀ y∈K,∀ ξ : Fin (m+1) → ℝ,
      lo*∑ i,ξ i*ξ i≤∑ i,∑ j,A i j y*ξ j*ξ i := by
    intro y hy ξ
    have hh := hEll.lower_bound hy (WithLp.toLp 2 ξ)
    have hnorm : ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1)))‖^2 =
        ∑ i,ξ i*ξ i := by
      simpa only [PiLp.toLp_apply,pow_two] using
        (EuclideanSpace.real_norm_sq_eq
          (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1))))
    have hquad : (M y).toQuadraticForm' (WithLp.toLp 2 ξ) =
        ∑ i,∑ j,A i j y*ξ j*ξ i := by
      simp only [M,Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,PiLp.toLp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hnorm,hquad] at hh
    exact hh
  have hU := (HalfSpace.isOpen_upper (m+1)).measurableSet
  have hAr : ∀ i j,∃ ar : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] ar ∧ EqOn ar (A i j) K := by
    intro i j
    exact exists_actual_native_global_representative_equal_to_local hU hK.measurableSet
      (a i j) (A i j) (hArep i j)
  choose ar hArAE hArEq using hAr
  have hFr : ∀ i,∃ fr : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fr ∧ EqOn fr (f i) K := by
    intro i
    exact exists_actual_native_global_representative_equal_to_local hU hK.measurableSet
      (F i) (f i) (hF i)
  choose fr hFrAE hFrEq using hFr
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent (m+1) (by omega)
  refine exists_actual_flat_linear_boundary_ambient_scalar_C1
    (K := CA) (M := CF) hq2 hq P0 hP0 hR hEll.pos hHi hβ0 hβ1
    ar ?_ ?_ ?_ ?_ a hArAE U F fr hFrAE ?_ hWeak
  · intro i j x hx y hy
    simpa only [hArEq i j (hBall hx),hArEq i j (hBall hy)] using
      hA i j x (hBall hx) y (hBall hy)
  · intro y hy
    have hr : (fun i j => ar i j y)=(fun i j => A i j y) :=
      funext (fun i => funext (fun j => hArEq i j (hBall hy)))
    rw [hr]
    exact hPos y (hBall hy)
  · intro y hy i j
    rw [hArEq i j (hBall hy)]
    exact hBound y (hBall hy) i j
  · intro y hy ξ
    have hr : ∀ i j,ar i j y=A i j y := fun i j => hArEq i j (hBall hy)
    simpa only [hr] using hLower y (hBall hy) ξ
  · intro i x hx y hy
    simpa only [hFrEq i (hBall hx),hFrEq i (hBall hy)] using
      hf i x (hBall hx) y (hBall hy)

end WeightedCalderon.CriticalRegularity
