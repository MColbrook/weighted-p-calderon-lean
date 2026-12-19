module
public import FullHolderMatrixDivergenceLinearOperator
public import FullHolderClosedDomainC2Reading
public import ActualFiniteMatrixLopFormula
/-! The actual full Holder matrix CLM has the SAME literal classical
divergence on any constructed compact C2 representative with its
true closed first/second derivative readings. Only C1 coefficients
and C2 scalar regularity are used. Actual full-jet derivative
realization and finite Frechet coordinate calculus are reused
with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.DistributionRegularity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem holderMatrixDivergenceCLM_value_eq_actual_Lop
    (Ω : Set E) (hΩ : IsOpen Ω) (r : E → closure Ω) (α : ℝ)
    (Ar dAr : Fin n → Fin n → HolderScalar (closure Ω) α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ 1 (a i j))
    (hAr : ∀ (i j : Fin n) (x : closure Ω),
      holderScalarValue (closure Ω) (Ar i j) x=a i j x)
    (hDAr : ∀ (i j : Fin n) (x : closure Ω),
      holderScalarValue (closure Ω) (dAr i j) x=PDE.partialDeriv i (a i j) x)
    (f : FullHolder2 (closure Ω) n r Ω hΩ α)
    (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (hDv : ∀ x : closure Ω,fderiv ℝ v x=
      ∑ i : Fin n,holderScalarValue (closure Ω) (f.val.2.1 i) x •
        (EuclideanSpace.proj i : E →L[ℝ] ℝ))
    (hDDv : ∀ (x : closure Ω) (j : Fin n),
      fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x=
        ∑ i : Fin n,holderScalarValue (closure Ω) (f.val.2.2 j i) x •
          (EuclideanSpace.proj i : E →L[ℝ] ℝ)) :
    ∀ x : closure Ω,
      holderScalarValue (closure Ω)
        (holderMatrixDivergenceCLM (closure Ω) n r Ω hΩ α Ar dAr f) x=
          CalderonN.Elliptic.Lop a v x := by
  have hFirst (j : Fin n) (x : closure Ω) :
      PDE.partialDeriv j v x=holderScalarValue (closure Ω) (f.val.2.1 j) x := by
    change fderiv ℝ v x (EuclideanSpace.single j 1)=_
    rw [hDv x,coordinateDifferential_apply_single]
  have hSecond (j i : Fin n) (x : closure Ω) :
      PDE.partialDeriv i (PDE.partialDeriv j v) x=
        holderScalarValue (closure Ω) (f.val.2.2 j i) x := by
    change fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)=_
    rw [hDDv x j,coordinateDifferential_apply_single]
  intro x
  letI : Nonempty (closure Ω) := ⟨x⟩
  rw [holderMatrixDivergenceCLM_value,
    actual_finite_matrix_Lop_formula a ha v hv x]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hDAr i j x,hAr i j x,hFirst j x,hSecond j i x]

end WeightedCalderon.HolderBanach
end
