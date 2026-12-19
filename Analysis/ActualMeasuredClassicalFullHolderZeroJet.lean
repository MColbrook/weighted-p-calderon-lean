module
public import ActualClosedClassicalFullHolderZeroJet
/-! Generic measured scalar readout of the SAME closed full zero jet.
The measure and scalar reading are ordinary parameters; the actual
AE identity is transported by the identity-on-domain selector.
This isolates Holder construction from native Sobolev coercions.
Codex AI, reusing the reviewed closed classical realization. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

theorem exists_actual_zero_fullHolder2_of_measured_classical_jet
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hMem : ∀ᵐ x ∂μ,x∈Ω)
    {γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hv : ContinuousOn v (closure Ω))
    (hGC : ∀ i,ContinuousOn (G i) (closure Ω))
    (hZero : ∀ x∈frontier Ω,v x=0)
    (C : ℝ≥0) (hHH : ∀ i j,HolderOnWith C γ (H i j) (closure Ω))
    (hDv : ∀ x∈Ω,HasFDerivAt v
      (∑ i : Fin n,G i x •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hDG : ∀ i,∀ x∈Ω,HasFDerivAt (G i)
      (∑ j : Fin n,H i j x •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hRead : v =ᵐ[μ] u) :
    ∃ Z : fullHolder2ZeroBoundary (closure Ω) n r Ω A.isOpen (γ : ℝ)
        {x | (x : EuclideanSpace ℝ (Fin n))∈frontier Ω},
      ((fun x => holderScalarValue (closure Ω) Z.val.val.1 (r x)) =ᵐ[μ] u) ∧
      (∀ (i : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.1 i) x=G i x) ∧
      ∀ (i j : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.2 i j) x=H i j x := by
  obtain ⟨Z,hZValue,hZGradient,hZHessian⟩ :=
    exists_actual_zero_fullHolder2_of_closed_classical_jet r hR hγ0 hγ1
      v G H hv hGC hZero C hHH hDv hDG
  refine ⟨Z,?_,hZGradient,hZHessian⟩
  filter_upwards [hMem,hRead] with x hxΩ hx
  exact (hZValue (r x)).trans ((congrArg v (hR x hxΩ)).trans hx)

end WeightedCalderon.HolderBanach
end
