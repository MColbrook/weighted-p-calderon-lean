module
public import FiniteCompactSmoothPartition
public import SupportedSmoothExtension
public import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic
/-! ONE genuine compact ambient smooth scalar from actual finite local smooth
functions on a real bounded open cover. Equality is preserved on an arbitrary
subset S of the compact covered set, so closure-interior matching is retained.
The partition is CONSTRUCTED. No norm/Holder budget, extension certificate or
single-chart restriction is assumed. Reuses the attributed actual Mathlib
partition, supported smoothness and finite-sum proofs. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_finite_compact_smooth_scalar_assembly_on_subset
    {n : ℕ} {I : Type*} [Fintype I]
    (K S : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hSK : S⊆K)
    (U : I → Set (EuclideanSpace ℝ (Fin n)))
    (hU : ∀ i,IsOpen (U i)) (hUb : ∀ i,Bornology.IsBounded (U i))
    (hCover : K⊆⋃ i,U i)
    (f : I → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i,ContDiffOn ℝ ∞ (f i) (U i))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hAgree : ∀ i x,x∈S → x∈U i → f i x=u x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ EqOn v u S := by
  classical
  obtain ⟨χ,hχ,hSum⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_finite_compact_smooth_partition
      K hK U hU hUb hCover
  have hPiece (i : I) : ContDiff ℝ ∞ (fun x => χ i x*f i x) ∧
      HasCompactSupport (fun x => χ i x*f i x) := by
    refine ⟨?_,(hχ i).2.1.mul_right⟩
    apply WeightedCalderon.BoundaryRapid.contDiff_of_smoothOn_zero_off_closed
      (U i) (tsupport (χ i)) (hU i) (isClosed_tsupport _) (hχ i).2.2 _
      ((hχ i).1.contDiffOn.mul (hf i))
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i,χ i x*f i x
  have hv : ContDiff ℝ ∞ v := ContDiff.sum (fun i _ => (hPiece i).1)
  have hvc : HasCompactSupport v := by
    have hFun : (∑ i : I,(fun x => χ i x*f i x))=v := by
      funext x
      simp only [Finset.sum_apply,v]
    rw [←hFun]
    exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => (hPiece i).2)
  refine ⟨v,hv,hvc,?_⟩
  intro x hx
  change (∑ i,χ i x*f i x)=u x
  calc
    _ = ∑ i,χ i x*u x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : χ i x=0
      · simp only [hz,zero_mul]
      · rw [hAgree i x hx ((hχ i).2.2 (subset_tsupport (χ i) hz))]
    _ = (∑ i,χ i x)*u x := by rw [Finset.sum_mul]
    _ = u x := by rw [hSum x (hSK hx),one_mul]

end WeightedCalderon.InterfaceGluing
