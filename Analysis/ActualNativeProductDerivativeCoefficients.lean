module
public import ActualZeroPreservingBoundedDerivativeExtension
public import ActualNativePositionGradientFlux
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum
/-! True bounded native coefficient rows of the state derivative of a joint
flux. Local smooth fluxes are extended only near their actual compact joint
range; global bounds are derived, and original derivatives are recovered there.
This constructs L-infinity classes, without a coefficient certificate premise.
PDEAtlas Apache-2.0, Mathlib and attributed compact extension reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem exists_actual_bounded_native_product_derivative_coefficients {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n)) (hΦ : ContDiff ℝ 1 Φ)
    (C : ℝ≥0) (hBound : ∀ z,‖fderiv ℝ Φ z‖ ≤ C)
    (Z : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hZ : AEStronglyMeasurable Z (domainMeasure n Ω)) :
    ∃ a : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j,(a i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => fderiv ℝ Φ (Z x) (0,EuclideanSpace.single j 1) i) ∧
      ∀ i j,‖a i j‖ ≤ C := by
  have hD : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have hc (i j : Fin n) : Continuous (fun z =>
      fderiv ℝ Φ z (0,EuclideanSpace.single j 1) i) := by fun_prop
  have hn (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (i j : Fin n) : ‖fderiv ℝ Φ z (0,EuclideanSpace.single j 1) i‖ ≤ C := by
    have hUnit : ‖((0 : EuclideanSpace ℝ (Fin n)),EuclideanSpace.single j (1 : ℝ))‖ = 1 := by simp
    calc
      _ ≤ ‖fderiv ℝ Φ z (0,EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖fderiv ℝ Φ z‖ * ‖((0 : EuclideanSpace ℝ (Fin n)),EuclideanSpace.single j (1 : ℝ))‖ :=
        (fderiv ℝ Φ z).le_opNorm _
      _ = ‖fderiv ℝ Φ z‖ := by rw [hUnit,mul_one]
      _ ≤ C := hBound z
  have hMem (i j : Fin n) : MemLp
      (fun x => fderiv ℝ Φ (Z x) (0,EuclideanSpace.single j 1) i) ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound ((hc i j).comp_aestronglyMeasurable hZ) C
      (Filter.Eventually.of_forall fun x => hn (Z x) i j)
  let a (i j : Fin n) : DerivLp n ∞ Ω := (hMem i j).toLp _
  have hRep (i j : Fin n) :
      (a i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => fderiv ℝ Φ (Z x) (0,EuclideanSpace.single j 1) i :=
    (hMem i j).coeFn_toLp
  refine ⟨a,hRep,?_⟩
  intro i j
  apply Lp.norm_top_le_of_ae_bound C.coe_nonneg
  exact (hRep i j).mono fun x hx => by rw [hx]; exact hn (Z x) i j

theorem exists_actual_local_native_product_derivative_coefficients {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n))
    (O K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0 = 0)
    (Z : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hZ : AEStronglyMeasurable Z (domainMeasure n Ω))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hRange : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S → Z x ∈ K) :
    ∃ (C : ℝ≥0) (a : Fin n → Fin n → DerivLp n ∞ Ω),
      (∀ i j,‖a i j‖ ≤ C) ∧
      ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
        a i j x = fderiv ℝ B (Z x) (0,EuclideanSpace.single j 1) i := by
  obtain ⟨Φ,C,V,hΦ,hCompact,hZero,hLip,hBound,hV,hKV,hVO,hEq,hD⟩ :=
    exists_actual_zero_preserving_bounded_derivative_extension hO hK hKO hB hB0
  obtain ⟨a,hRep,hNorm⟩ := exists_actual_bounded_native_product_derivative_coefficients
    Φ (hΦ.of_le (by simp)) C hBound Z hZ
  refine ⟨C,a,hNorm,?_⟩
  intro i j
  filter_upwards [hRep i j,hRange] with x hx hr
  intro hs
  rw [hx,hD (hKV (hr hs))]

end WeightedCalderon.CriticalRegularity
