module
public import FullHolderMatrixDivergenceLinearOperator
public import FullHolderSecondJetFirstJetProjections
public import FullHolderZeroMatrixDifference
import Mathlib.Tactic
/-! Entire full-second-jet kernel reduction in a genuinely light context:
generic metric X and measure, no native Sobolev or original-domain inputs.
The concrete native theorem supplies scalar energy uniqueness, and genuine
closed-jet uniqueness supplies the separate actual scalar determination. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem holderZeroMatrixDivergenceCLM_injective_of_first_jet_scalar_kernel
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (Ar dAr : Fin n → Fin n → HolderScalar X a)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hScalarUnique : ∀ (f g : FullHolder2 X n r Ω hΩ a),
      (∀ x : X,holderScalarValue X f.val.1 x=holderScalarValue X g.val.1 x) → f=g)
    (hKernel : ∀
      (f : FullHolder1 X n r Ω hΩ a)
      (rows : Fin n → FullHolder1 X n r Ω hΩ a),
      (∀ j,(rows j).val.1=f.val.2 j) →
      (∀ x∈B,holderScalarValue X f.val.1 x=0) →
      ((fun x => ∑ i : Fin n,∑ j : Fin n,
        (holderScalarValue X (dAr i j) (r x)*holderScalarValue X (f.val.2 j) (r x)+
          holderScalarValue X (Ar i j) (r x)*holderScalarValue X ((rows j).val.2 i) (r x)))
          =ᵐ[μ] fun _ => 0) →
      ∀ x : X,holderScalarValue X f.val.1 x=0) :
    Function.Injective (holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr) := by
  classical
  letI : Nonempty X := ⟨r 0⟩
  have hZero : ∀ v : fullHolder2ZeroBoundary X n r Ω hΩ a B,
      holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr v=0 → v=0 := by
    intro v hv
    let f1 : FullHolder1 X n r Ω hΩ a :=
      fullHolder2FirstJetProjection X n r Ω hΩ a v.val
    let rows : Fin n → FullHolder1 X n r Ω hΩ a :=
      fun j => fullHolder2RowFirstJetProjection X n r Ω hΩ a v.val j
    have hRows : ∀ j,(rows j).val.1=f1.val.2 j := by
      intro j
      change (fullHolder2RowFirstJetProjection X n r Ω hΩ a v.val j).val.1=
        (fullHolder2FirstJetProjection X n r Ω hΩ a v.val).val.2 j
      rw [fullHolder2RowFirstJetProjection_scalar,fullHolder2FirstJetProjection_gradient]
    have hZeroB : ∀ x∈B,holderScalarValue X f1.val.1 x=0 := by
      intro x hx
      change holderScalarValue X (fullHolder2FirstJetProjection X n r Ω hΩ a v.val).val.1 x=0
      rw [fullHolder2FirstJetProjection_scalar]
      exact v.property x hx
    have hDivZero :
        (fun x => ∑ i : Fin n,∑ j : Fin n,
          (holderScalarValue X (dAr i j) (r x)*holderScalarValue X (f1.val.2 j) (r x)+
            holderScalarValue X (Ar i j) (r x)*holderScalarValue X ((rows j).val.2 i) (r x)))
          =ᵐ[μ] fun _ => 0 := by
      apply Filter.Eventually.of_forall
      intro x
      have hOp : holderScalarValue X
          (holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr v) (r x)=0 := by
        rw [hv]
        rfl
      rw [holderZeroMatrixDivergenceCLM_value] at hOp
      simpa only [f1,rows,fullHolder2FirstJetProjection_gradient,
        fullHolder2RowFirstJetProjection_gradient] using hOp
    have hScalarZero := hKernel f1 rows hRows hZeroB hDivZero
    have hJetZero : v.val=0 := by
      apply hScalarUnique
      intro x
      change holderScalarValue X v.val.val.1 x=0
      simpa only [f1,fullHolder2FirstJetProjection_scalar] using hScalarZero x
    exact Subtype.ext hJetZero
  intro f g hfg
  have hDiff : fullHolderZeroDifference X n r Ω hΩ a B f g=0 :=
    hZero _ (fullHolderZeroDifference_in_kernel_of_image_eq X n r Ω hΩ a B Ar dAr f g hfg)
  apply Subtype.ext
  apply hScalarUnique
  intro x
  have hx := congrArg
    (fun v : fullHolder2ZeroBoundary X n r Ω hΩ a B => holderScalarValue X v.val.val.1 x) hDiff
  rw [fullHolderZeroDifference_scalar] at hx
  change holderScalarValue X f.val.val.1 x-holderScalarValue X g.val.val.1 x=0 at hx
  exact sub_eq_zero.mp hx

end WeightedCalderon.HolderBanach
end
