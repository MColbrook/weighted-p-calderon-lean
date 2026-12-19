module
public import FullHolderClosedDomainC2Reading
/-! A full closed Holder jet is determined by its actual scalar values on
the entire domain closure. Derivative uniqueness is applied on the open
domain and genuine C1 extensions / continuity propagate it to the frontier.
No independent derivative data may survive at the boundary. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem fullHolder1_eq_of_closed_scalar_values
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (f g : FullHolder1 (closure U) n r U hU.isOpen a)
    (hValues : ∀ x : closure U,
      holderScalarValue (closure U) f.val.1 x=
        holderScalarValue (closure U) g.val.1 x) : f=g := by
  obtain ⟨F,hF,hFc,hFRead,hFDRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a f
  obtain ⟨G,hG,hGc,hGRead,hGDRead⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a g
  have hEq : ∀ x∈U,F x=G x := by
    intro x hx
    exact (hFRead ⟨x,subset_closure hx⟩).trans
      ((hValues ⟨x,subset_closure hx⟩).trans (hGRead ⟨x,subset_closure hx⟩).symm)
  have hDEq : ∀ x∈U,fderiv ℝ F x=fderiv ℝ G x := by
    intro x hx
    have heq : F=ᶠ[𝓝 x] G := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact hEq y hy
    exact heq.fderiv_eq
  have hDClosed : ∀ x∈closure U,fderiv ℝ F x=fderiv ℝ G x :=
    closure_minimal hDEq
      (isClosed_eq (hF.continuous_fderiv (by norm_num))
        (hG.continuous_fderiv (by norm_num)))
  have hValue : f.val.1=g.val.1 :=
    holderScalar_value_injective (closure U) a (funext hValues)
  have hGradient : f.val.2=g.val.2 := by
    funext i
    apply holderScalar_value_injective (closure U) a
    funext x
    have he := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) (hDClosed x x.property)
    rw [hFDRead x,hGDRead x,coordinateDifferential_apply_single,
      coordinateDifferential_apply_single] at he
    exact he
  exact Subtype.ext (Prod.ext hValue hGradient)

theorem fullHolder2_eq_of_closed_scalar_values
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (f g : FullHolder2 (closure U) n r U hU.isOpen a)
    (hValues : ∀ x : closure U,
      holderScalarValue (closure U) f.val.1 x=
        holderScalarValue (closure U) g.val.1 x) : f=g := by
  let f1 : FullHolder1 (closure U) n r U hU.isOpen a :=
    ⟨(f.val.1,f.val.2.1),f.property.1⟩
  let g1 : FullHolder1 (closure U) n r U hU.isOpen a :=
    ⟨(g.val.1,g.val.2.1),g.property.1⟩
  have heq1 := fullHolder1_eq_of_closed_scalar_values r hR a f1 g1 hValues
  have hGrad : f.val.2.1=g.val.2.1 :=
    congrArg (fun F : FullHolder1 (closure U) n r U hU.isOpen a => F.val.2) heq1
  have hHess : f.val.2.2=g.val.2.2 := by
    funext i
    let fi : FullHolder1 (closure U) n r U hU.isOpen a :=
      ⟨(f.val.2.1 i,f.val.2.2 i),ClosedSubmodule.mem_iInf.mp f.property.2 i⟩
    let gi : FullHolder1 (closure U) n r U hU.isOpen a :=
      ⟨(g.val.2.1 i,g.val.2.2 i),ClosedSubmodule.mem_iInf.mp g.property.2 i⟩
    have hRead : ∀ x : closure U,
        holderScalarValue (closure U) fi.val.1 x=
          holderScalarValue (closure U) gi.val.1 x := by
      intro x
      change holderScalarValue (closure U) (f.val.2.1 i) x=_
      rw [hGrad]
    have hei := fullHolder1_eq_of_closed_scalar_values r hR a fi gi hRead
    exact congrArg (fun F : FullHolder1 (closure U) n r U hU.isOpen a => F.val.2) hei
  exact Subtype.ext (Prod.ext
    (holderScalar_value_injective (closure U) a (funext hValues)) (Prod.ext hGrad hHess))

end WeightedCalderon.HolderBanach
end
