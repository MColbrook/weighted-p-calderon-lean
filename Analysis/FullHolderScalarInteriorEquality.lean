module
public import FullHolderOpenDomainLocality
/-! Actual full Holder scalars are equal when their readings agree
on the original domain. The existing proved closure-zero theorem
is applied to their genuine algebra difference. This light lemma
fixes the algebra operation before native PDE composition.
Codex AI; parent Tietze/closure uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem holderScalar_eq_of_interior_reading {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a : ℝ) (f g : HolderScalar (closure Ω) a)
    (hEq : ∀ x∈Ω,holderScalarValue (closure Ω) f (r x)=
      holderScalarValue (closure Ω) g (r x)) : f=g := by
  apply sub_eq_zero.mp
  apply holderScalar_eq_zero_of_interior_reading Ω r hR a (f-g)
  intro x hx
  change holderScalarValue (closure Ω) f (r x)-
    holderScalarValue (closure Ω) g (r x)=0
  exact sub_eq_zero.mpr (hEq x hx)

end WeightedCalderon.HolderBanach
end
