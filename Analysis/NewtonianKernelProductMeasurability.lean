module
public import NativeWeightedColumnMatrixLaw
public import NewtonianProductFubini
import Mathlib.Tactic

/-! Genuine joint measurability and product majorants for the SAME signed
off-diagonal kernel and rough load. Atomlessness discards only actual null
diagonal/fibre sets. No across-pole column follows from joint L1.
Codex AI; Mathlib ordinary product measure tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem euclidean_restricted_product_ae_distinct (B C : Set E) :
    ∀ᵐ p ∂((volume.restrict B).prod (volume.restrict C)),p.1≠p.2 := by
  apply (Measure.ae_prod_iff_ae_ae ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet)).mpr
  exact ae_of_all _ fun x => (ae_restrict_of_ae (volume.ae_ne x)).mono (fun y hy => Ne.symm hy)

theorem offDiagonal_kernel_aestronglyMeasurable_on_product
    (S B C : Set E) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBS : B⊆S) (hCS : C⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S)) :
    AEStronglyMeasurable G ((volume.restrict B).prod (volume.restrict C)) := by
  let ν : Measure (E×E) := (volume : Measure E).prod volume
  let s : Set (E×E) := B ×ˢ C
  let diag : Set (E×E) := {p | p.1=p.2}
  have hD : ∀ᵐ p ∂ν,p.1≠p.2 := by
    simpa only [Measure.restrict_univ] using euclidean_restricted_product_ae_distinct
      (univ : Set E) univ
  have heSet : s\diag=ᵐ[ν] s := by
    filter_upwards [hD] with p hp
    simp only [Set.mem_sdiff,diag,mem_setOf_eq,hp,not_false_eq_true,and_true]
  have he : ν.restrict (s\diag)=ν.restrict s := Measure.restrict_congr_set heSet
  have hCont : ContinuousOn G (s\diag) := hG.mono (by
    intro p hp
    exact ⟨hBS hp.1.1,hCS hp.1.2,fun h => hp.2 h⟩)
  have hDiag : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hMeas : AEStronglyMeasurable G (ν.restrict (s\diag)) :=
    hCont.aestronglyMeasurable ((hB.prod hC).diff hDiag)
  rw [Measure.prod_restrict]
  change AEStronglyMeasurable G (ν.restrict s)
  rw [← he]
  exact hMeas

theorem offDiagonal_power_kernel_load_product
    (S B : Set E) (hB : MeasurableSet B) (hBS : B⊆S)
    (G : E×E → ℝ) (hG : ContinuousOn G (OffDiagonal S))
    (q : E) (F : E → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict B))
    (k : ℕ) (Cg Cf : ℝ) (hCg : 0≤Cg) (hCf : 0≤Cf)
    (hGPow : ∀ x∈B,∀ y∈B,x≠y → |G (x,y)|≤Cg/dist x y^k)
    (hFPow : ∀ y∈B,y≠q → |F y|≤Cf/dist y q^k) :
    AEStronglyMeasurable (fun p : E×E => G p*F p.2)
      ((volume.restrict B).prod (volume.restrict B)) ∧
    ∀ᵐ p ∂((volume.restrict B).prod (volume.restrict B)),
      ‖G p*F p.2‖≤(Cg*Cf)*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹) := by
  let μ : Measure E := volume.restrict B
  refine ⟨(offDiagonal_kernel_aestronglyMeasurable_on_product S B B hB hB hBS hBS G hG).mul
    hF.comp_snd,?_⟩
  have hMem : ∀ᵐ p ∂μ.prod μ,p.1∈B ∧ p.2∈B := by
    apply (Measure.ae_prod_iff_ae_ae (hB.prod hB)).mpr
    filter_upwards [self_mem_ae_restrict hB] with x hx
    filter_upwards [self_mem_ae_restrict hB] with y hy
    exact ⟨hx,hy⟩
  have hNq : ∀ᵐ p ∂μ.prod μ,p.2≠q := by
    apply (Measure.ae_prod_iff_ae_ae ((isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet)).mpr
    exact ae_of_all _ fun _ => ae_restrict_of_ae (volume.ae_ne q)
  filter_upwards [hMem,euclidean_restricted_product_ae_distinct B B,hNq] with p hp hxy hyq
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤(Cg/dist p.1 p.2^k)*(Cf/dist p.2 q^k) :=
      mul_le_mul (hGPow p.1 hp.1 p.2 hp.2 hxy) (hFPow p.2 hp.2 hyq)
        (abs_nonneg _) (div_nonneg hCg (pow_nonneg dist_nonneg _))
    _ =(Cg*Cf)*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹) := by
      simp only [div_eq_mul_inv]
      ring

end WeightedCalderon.DistributionRegularity
