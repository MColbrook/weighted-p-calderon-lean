module
public import ActualCompactHolderScalarReading
public import ActualFullHolderZeroContinuousTopJet
/-! Raw closed classical readings produce the SAME full zero-boundary
Holder two-jet. Scalar/gradient retraction germs and top Holder
realization are isolated from native weak-state imports, so the
genuine normed-space structures are fixed before PDE composition.
No native or Schauder regularity is asserted by this auxiliary.
Codex AI, reusing the reviewed actual continuous-top-jet proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

theorem exists_actual_zero_fullHolder2_of_closed_classical_jet
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x)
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
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    ∃ Z : fullHolder2ZeroBoundary (closure Ω) n r Ω A.isOpen (γ : ℝ)
        {x | (x : EuclideanSpace ℝ (Fin n))∈frontier Ω},
      (∀ x : closure Ω,holderScalarValue (closure Ω) Z.val.val.1 x=v x) ∧
      (∀ (i : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.1 i) x=G i x) ∧
      ∀ (i j : Fin n) (x : closure Ω),
        holderScalarValue (closure Ω) (Z.val.val.2.2 i j) x=H i j x := by
  classical
  let fc : C(closure Ω,ℝ) :=
    ⟨fun x => v x,continuousOn_iff_continuous_restrict.mp hv⟩
  let gc : Fin n → C(closure Ω,ℝ) := fun i =>
    ⟨fun x => G i x,continuousOn_iff_continuous_restrict.mp (hGC i)⟩
  have hTop (i j : Fin n) :=
    exists_actual_holderScalar_of_compact_holder_reading
      (closure Ω) A.bounded.isCompact_closure (H i j) hγ0 (hHH i j)
  choose HC hHCRead using hTop
  have hfg : ∀ x∈Ω,HasFDerivAt (fun y => fc (r y))
      (∑ i : Fin n,gc i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro x hx
    change HasFDerivAt (fun y => v (r y))
      (∑ i : Fin n,G i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x
    rw [hR x hx]
    apply (hDv x hx).congr_of_eventuallyEq
    filter_upwards [A.isOpen.mem_nhds hx] with y hy
    exact congrArg v (hR y hy)
  have hgH : ∀ i : Fin n,∀ x∈Ω,HasFDerivAt (fun y => gc i (r y))
      (∑ j : Fin n,holderScalarValue (closure Ω) (HC i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i x hx
    have hSum :
        (∑ j : Fin n,holderScalarValue (closure Ω) (HC i j) (r x) •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) =
        ∑ j : Fin n,H i j x •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hHCRead i j (r x),hR x hx]
    rw [hSum]
    change HasFDerivAt (fun y => G i (r y)) _ x
    apply (hDG i x hx).congr_of_eventuallyEq
    filter_upwards [A.isOpen.mem_nhds hx] with y hy
    exact congrArg (G i) (hR y hy)
  have hZeroFC : ∀ x : closure Ω,
      (x : EuclideanSpace ℝ (Fin n))∈frontier Ω → fc x=0 := by
    intro x hx
    exact hZero x hx
  obtain ⟨Z,hFValue,hFGradient,hFHessian⟩ :=
    exists_actual_zero_fullHolder2_of_continuous_top_jet r hR (γ : ℝ)
      γ.coe_nonneg (by exact_mod_cast hγ1) fc gc HC hfg hgH hZeroFC
  refine ⟨Z,?_,?_,?_⟩
  · intro x
    exact hFValue x
  · intro i x
    exact hFGradient i x
  · intro i j x
    rw [hFHessian]
    exact hHCRead i j x

end WeightedCalderon.HolderBanach
end
