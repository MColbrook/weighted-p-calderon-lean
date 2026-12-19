module
public import FullHolderContinuousTopJetRealization
/-! Zero-frontier packaging of the actual continuous-top-jet
realization is factored before native weak-state use. This opaque
mathematical lemma keeps the SAME scalar, gradient and Hessian,
and constructs true closed-submodule membership. It adds no
regularity or derivative assumptions beyond the actual parent.
Codex AI, reusing the attributed reviewed full-jet proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

theorem exists_actual_zero_fullHolder2_of_continuous_top_jet
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (f : C(closure Ω,ℝ)) (g : Fin n → C(closure Ω,ℝ))
    (H : Fin n → Fin n → HolderScalar (closure Ω) a)
    (hfg : ∀ x∈Ω,HasFDerivAt (fun y => f (r y))
      (∑ i : Fin n,g i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hgH : ∀ i : Fin n,∀ x∈Ω,HasFDerivAt (fun y => g i (r y))
      (∑ j : Fin n,holderScalarValue (closure Ω) (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hZero : ∀ x : closure Ω,
      (x : EuclideanSpace ℝ (Fin n))∈frontier Ω → f x=0) :
    ∃ Z : fullHolder2ZeroBoundary (closure Ω) n r Ω A.isOpen a
        {x | (x : EuclideanSpace ℝ (Fin n))∈frontier Ω},
      (∀ x : closure Ω,holderScalarValue (closure Ω) Z.val.val.1 x=f x) ∧
      (∀ (i : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.1 i) x=g i x) ∧
      Z.val.val.2.2=H := by
  obtain ⟨F,hFValue,hFGradient,hFHessian⟩ :=
    exists_actual_fullHolder2_of_continuous_top_jet r hR a ha0 ha1 f g H hfg hgH
  have hMem : F∈fullHolder2ZeroBoundary (closure Ω) n r Ω A.isOpen a
      {x | (x : EuclideanSpace ℝ (Fin n))∈frontier Ω} := by
    intro x hx
    exact (hFValue x).trans (hZero x hx)
  exact ⟨⟨F,hMem⟩,hFValue,hFGradient,hFHessian⟩

end WeightedCalderon.HolderBanach
end
