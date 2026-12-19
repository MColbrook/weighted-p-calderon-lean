module
public import FullHolderScalarEvaluation
public import Mathlib.Topology.TietzeExtension
public import PDE.FDeriv.Operators
/-! Exact open-domain locality for the actual divergence and closure-value
uniqueness for a full Holder scalar. Codex AI; scalar Tietze, derivative
germs and continuity on the genuine domain closure are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_divergence_eq_of_eqOn_open {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hFG : EqOn F G U) {x : EuclideanSpace ℝ (Fin n)} (hx : x∈U) :
    PDE.divergence F x=PDE.divergence G x := by
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (fun y => F y i)=ᶠ[𝓝 x] (fun y => G y i) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact congrArg (fun v => v i) (hFG hy)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) heq.fderiv_eq

theorem holderScalar_eq_zero_of_interior_reading {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x) (a : ℝ)
    (f : HolderScalar (closure U) a)
    (hZero : ∀ x∈U,holderScalarValue (closure U) f (r x)=0) : f=0 := by
  let fC : C(closure U,ℝ) :=
    ⟨holderScalarValue (closure U) f,f.val.1.continuous⟩
  obtain ⟨F,hF⟩ := fC.exists_restrict_eq isClosed_closure
  have hRead (x : closure U) : F x=holderScalarValue (closure U) f x :=
    congrArg (fun H : C(closure U,ℝ) => H x) hF
  have hFZero : ∀ x∈U,F x=0 := by
    intro x hx
    have he := hRead (r x)
    rw [hR x hx] at he
    exact he.trans (hZero x hx)
  have hZeroClosed : ∀ x∈closure U,F x=0 :=
    closure_minimal hFZero (isClosed_eq F.continuous continuous_const)
  apply holderScalar_value_injective (closure U) a
  funext x
  exact (hRead x).symm.trans (hZeroClosed x x.property)

end WeightedCalderon.HolderBanach
end
