module
public import NativeParametricMetricResidual
public import PoissonCorrectionClosedProductSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Actual compact local-coordinate jet budgets for the physical residual.
The constants are constructed from the true compact set and actual derivatives
of the chart/density. The bound accepts the already proved jets of the residual
at their actual images; no desired physical decay is postulated.
Codex AI; Mathlib Faà di Bruno bounds and the attributed
pinned finite-jet bilinear estimate are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Finset CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem exists_local_compact_standard_jet_bound
    {U J : Set E} (hU : IsOpen U) (hJ : IsCompact J) (hJU : J⊆U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (N : ℕ) :
    ∃ D : ℝ,1≤D ∧ ∀ q∈J,∀ j≤N,‖iteratedFDeriv ℝ j f q‖≤D := by
  have hd (j : Fin (N+1)) :
      ContinuousOn (fun q => ‖iteratedFDeriv ℝ j.val f q‖) U :=
    fun q hq => ((hf.contDiffAt (hU.mem_nhds hq)).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  have hB (j : Fin (N+1)) : ∃ C : ℝ,0≤C ∧
      ∀ q∈J,‖iteratedFDeriv ℝ j.val f q‖≤C := by
    obtain ⟨r,hr⟩ := hJ.bddAbove_image ((hd j).mono hJU)
    exact ⟨max 0 r,le_max_left _ _,fun q hq =>
      (hr ⟨q,hq,rfl⟩).trans (le_max_right _ _)⟩
  choose C hC hB using hB
  let D := 1+∑ j : Fin (N+1),C j
  refine ⟨D,le_add_of_nonneg_right (sum_nonneg fun j _ => hC j),?_⟩
  intro q hq j hj
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (hB i q hq).trans
    ((single_le_sum (fun k _ => hC k) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))

theorem exists_compact_closed_target_pullback_jet_budget
    {U J : Set E} {V : Set F} (hU : IsOpen U) (hV : UniqueDiffOn ℝ V)
    (hJ : IsCompact J) (hJU : J⊆U)
    (T : E → F) (hT : ContDiffOn ℝ ∞ T U) (hTU : MapsTo T U V)
    (N : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ (f : F → G),ContDiffOn ℝ ∞ f V →
      ∀ C W : ℝ,0≤C → 0≤W →
      (∀ q∈J,∀ i≤N,‖iteratedFDerivWithin ℝ i f V (T q)‖≤C*W) →
      ∀ q∈J,∀ j≤N,‖iteratedFDeriv ℝ j (f ∘ T) q‖≤A*C*W := by
  obtain ⟨D,hD,hDB⟩ := exists_local_compact_standard_jet_bound hU hJ hJU hT N
  refine ⟨(N.factorial : ℝ)*D^N,by positivity,?_⟩
  intro f hf C W hC hW hBounds q hq j hj
  have hc : ∀ i,i≤j → ‖iteratedFDerivWithin ℝ i f V (T q)‖≤C*W := by
    intro i hi
    exact hBounds q hq i (hi.trans hj)
  have hd : ∀ i : ℕ, 1 ≤ i → i ≤ j →
      ‖iteratedFDerivWithin ℝ i T U q‖≤D^i := by
    intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen i hU (hJU hq)]
    exact (hDB q hq i (hij.trans hj)).trans (le_self_pow₀ hD (by omega))
  have H := norm_iteratedFDerivWithin_comp_le hf hT
    (by simp : (j : ℕ∞ω)≤(∞ : ℕ∞ω)) hV hU.uniqueDiffOn
    hTU (hJU hq) hc hd
  rw [iteratedFDerivWithin_of_isOpen j hU (hJU hq)] at H
  calc
    _ ≤ (j.factorial : ℝ)*(C*W)*D^j := H
    _ ≤ (N.factorial : ℝ)*(C*W)*D^N := mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
        (mul_nonneg hC hW))
      (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity)
    _ = ((N.factorial : ℝ)*D^N)*C*W := by ring

variable {H Z : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_compact_closed_target_bilinear_readout_jet_budget
    {U J : Set E} {V : Set F} (hU : IsOpen U) (hV : UniqueDiffOn ℝ V)
    (hJ : IsCompact J) (hJU : J⊆U)
    (T : E → F) (hT : ContDiffOn ℝ ∞ T U) (hTU : MapsTo T U V)
    (c : E → H) (hc : ContDiffOn ℝ ∞ c U)
    (B : H →L[ℝ] G →L[ℝ] Z) (N : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ (f : F → G),ContDiffOn ℝ ∞ f V →
      ∀ C W : ℝ,0≤C → 0≤W →
      (∀ q∈J,∀ i≤N,‖iteratedFDerivWithin ℝ i f V (T q)‖≤C*W) →
      ∀ q∈J,∀ j≤N,
        ‖iteratedFDeriv ℝ j (fun z => B (c z) (f (T z))) q‖≤A*C*W := by
  obtain ⟨A,hA,hComp⟩ := exists_compact_closed_target_pullback_jet_budget (G := G)
    hU hV hJ hJU T hT hTU N
  obtain ⟨D,hD,hDB⟩ := exists_local_compact_standard_jet_bound hU hJ hJU hc N
  refine ⟨‖B‖*2^N*D*A,by positivity,?_⟩
  intro f hf C W hC hW hBounds q hq j hj
  have hg := hf.comp hT hTU
  have H := ShrinkingSpheres.norm_iteratedFDeriv_bilinear_common_bound B c (f ∘ T) q
    (hc.contDiffAt (hU.mem_nhds (hJU hq)))
    (hg.contDiffAt (hU.mem_nhds (hJU hq))) N D (A*C*W)
    (zero_le_one.trans hD) (by positivity)
    (hDB q hq) (hComp f hf C W hC hW hBounds q hq) j hj
  exact H.trans_eq (by ring)

end WeightedCalderon.DistributionRegularity
