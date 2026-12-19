module

public import AtlasFlattenSigned
public import NativeTraceIdeal

/-! True global derivative-tail admissibility survives adding a genuine H2
smooth datum with an actual bounded weak gradient. The source tail level
increases only by the datum cap. The actual native trace order ideal proves
H10 from AE positive-tail domination, without continuity or an unknown
normal trace. Reuse attributed actual native graph/trace lattice and cutoff
tail constructions. New assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Approximation.UpToBoundary WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_signed_tail_H10_of_H2_add_bounded_datum {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (P : InwardPartition Ω)
    (W G : WkpSpaceOn (m+1) 2 2 Ω) (k N : ℝ)
    (hG : ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ i : Fin (m+1),
      |baseRepresentative (partialDerivCLM i G) x|≤N)
    (hW : ∀ i : Fin (m+1),
      actualPhysicalUpperTail A k (partialDerivCLM i W) ∈
        (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule ∧
      actualPhysicalUpperTail A k (-partialDerivCLM i W) ∈
        (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule) :
    ∀ i : Fin (m+1),
      actualPhysicalUpperTail A (k+N) (partialDerivCLM i (W+G)) ∈
        (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule ∧
      actualPhysicalUpperTail A (k+N) (-partialDerivCLM i (W+G)) ∈
        (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω := A
  intro i
  have hadd : baseRepresentative (partialDerivCLM i (W+G))=ᵐ[domainMeasure (m+1) Ω]
      fun x => baseRepresentative (partialDerivCLM i W) x+baseRepresentative (partialDerivCLM i G) x := by
    change (wkpBaseCoordinateCLM (partialDerivCLM i (W+G)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    simp only [map_add]
    exact Lp.coeFn_add _ _
  have hnegSum : baseRepresentative (-partialDerivCLM i (W+G))=ᵐ[domainMeasure (m+1) Ω]
      fun x => -baseRepresentative (partialDerivCLM i (W+G)) x := by
    change (wkpBaseCoordinateCLM (-partialDerivCLM i (W+G)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hnegW : baseRepresentative (-partialDerivCLM i W)=ᵐ[domainMeasure (m+1) Ω]
      fun x => -baseRepresentative (partialDerivCLM i W) x := by
    change (wkpBaseCoordinateCLM (-partialDerivCLM i W) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  constructor
  · apply nativeC1_mem_H10_of_abs_base_dominated P
      (⟨actualPhysicalUpperTail A k (partialDerivCLM i W),(hW i).1⟩ : H10SpaceOn (m+1) Ω)
      (actualPhysicalUpperTail A (k+N) (partialDerivCLM i (W+G)))
    filter_upwards [actualPhysicalUpperTail_base_ae A (k+N) (partialDerivCLM i (W+G)),
      actualPhysicalUpperTail_base_ae A k (partialDerivCLM i W),hadd,hG] with x ht hs ha hg
    rw [ht,hs,abs_of_nonneg (le_max_right _ _),ha]
    apply max_le_max _ le_rfl
    linarith [(abs_le.mp (hg i)).2]
  · apply nativeC1_mem_H10_of_abs_base_dominated P
      (⟨actualPhysicalUpperTail A k (-partialDerivCLM i W),(hW i).2⟩ : H10SpaceOn (m+1) Ω)
      (actualPhysicalUpperTail A (k+N) (-partialDerivCLM i (W+G)))
    filter_upwards [actualPhysicalUpperTail_base_ae A (k+N) (-partialDerivCLM i (W+G)),
      actualPhysicalUpperTail_base_ae A k (-partialDerivCLM i W),hadd,hnegSum,hnegW,hG]
      with x ht hs ha hns hnw hg
    rw [ht,hs,abs_of_nonneg (le_max_right _ _),hns,hnw,ha]
    apply max_le_max _ le_rfl
    linarith [(abs_le.mp (hg i)).1]

end WeightedCalderon.CriticalRegularity
