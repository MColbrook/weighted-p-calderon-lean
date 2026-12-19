module

public import LocalNativeTestMultiplier
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Locality for actual native LF distributions. A finite smooth partition
subordinate to a genuine compact support is constructed internally; no local
to global or partition certificate is assumed. Reuse: pinned Mathlib compact
subcovers and SmoothPartitionOfUnity (Apache-2.0), and the attributed actual
native test inclusion. New AI proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Metric TopologicalSpace
open scoped ContDiff Distributions Manifold
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeDistribution_eq_zero_of_locally_zero
    (S : Opens E) (T : 𝓓'(S,ℝ))
    (hlocal : ∀ x ∈ (S : Set E), ∃ (O : Opens E) (hOS : O ≤ S),
      x ∈ (O : Set E) ∧ ∀ φ : 𝓓(O,ℝ), T (enlargeNativeTest hOS φ)=0) :
    T=0 := by
  classical
  ext φ
  let K := tsupport (φ : E → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hloc (x : K) := hlocal x.val (φ.tsupport_subset x.property)
  choose O hOS hxO hzero using hloc
  let W (x : K) : Set E := (O x : Set E) ∩ ball x.val 1
  have hWo (x : K) : IsOpen (W x) := (O x).isOpen.inter isOpen_ball
  have hxW (x : K) : x.val ∈ W x := ⟨hxO x,mem_ball_self zero_lt_one⟩
  have hcover : K ⊆ ⋃ x : K,W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxW ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover W hWo hcover
  let c : Fin s.card ≃ s := s.equivFin.symm
  let W0 (i : Fin s.card) := W (c i).val
  have hW0o (i : Fin s.card) : IsOpen (W0 i) := hWo _
  have hW0b (i : Fin s.card) : Bornology.IsBounded (W0 i) :=
    isBounded_ball.subset inter_subset_right
  have hW0cover : K ⊆ ⋃ i,W0 i := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨c.symm ⟨j,hj⟩,by simpa only [W0,c.apply_symm_apply] using hxj⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,E) hK.isClosed W0 hW0o hW0cover
  let ψ (i : Fin s.card) : 𝓓(O (c i).val,ℝ) :=
    ⟨(fun x => φ x*ρ i x),φ.contDiff.mul (ρ i).contMDiff.contDiff,
      φ.hasCompactSupport.mul_right,
      tsupport_mul_subset_right.trans (fun x hx => (hρ i hx).1)⟩
  have heq : φ = ∑ i,enlargeNativeTest (hOS (c i).val) (ψ i) := by
    ext x
    change φ x = (∑ i,enlargeNativeTest (hOS (c i).val) (ψ i)) x
    let ev : 𝓓(S,ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => f x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev : (∑ i,enlargeNativeTest (hOS (c i).val) (ψ i)) x =
        ∑ i,(enlargeNativeTest (hOS (c i).val) (ψ i)) x :=
      map_sum ev _ _
    rw [hev]
    change φ x = ∑ i,φ x*ρ i x
    by_cases hx : x ∈ K
    · have hsum : ∑ i,ρ i x=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [← Finset.mul_sum,hsum,mul_one]
    · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hz,zero_mul,Finset.sum_const_zero]
  rw [heq,map_sum]
  exact Finset.sum_eq_zero (fun i _ => hzero _ (ψ i))

end WeightedCalderon.DistributionRegularity
