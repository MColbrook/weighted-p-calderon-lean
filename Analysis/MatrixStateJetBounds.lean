module

public import MatrixSourceClassical
public import MatrixCutoffJetBounds

/-! Genuine compact annular jet bounds in the ORIGINAL H1 state norm, with no
forcing norm. Only a true homogeneous restricted weak equation is an input.
This supports derivative-source loads without bounding a test derivative by
its L2 value norm. All constants precede states/readings/points.
AI-author Codex AI; actual classical identification, generic
SPD interior bounds, compact Leibniz estimates and native restriction are reused
with their previously preserved PDEAtlas/Mathlib/OpenAICalderon attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open CalderonN CalderonN.Elliptic

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_matrix_restrictedState_jet_bound
    (Ω : Opens E) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : WkpSpaceOn n 1 2 (Ω : Set E)) (f : E → ℝ),
      ContDiffOn ℝ ∞ f U →
      f =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) →
      IsInteriorWeakDivergenceSolution A 0 (restrictCLM hU.measurableSet hUΩ u) →
      ∀ x ∈ L, ‖iteratedFDeriv ℝ k f x‖ ≤ B*‖u‖ := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  let J : WkpSpaceOn n 1 2 (Ω : Set E) →L[ℝ] DerivLp n 2 U :=
    (restrictDerivLp hUΩ).comp wkpBaseCoordinateCLM
  obtain ⟨B,hB,hjet⟩ := exists_matrix_interior_jet_bound U hU a ha hpos L hL hLU k
  refine ⟨B*‖J‖,mul_nonneg hB J.opNorm_nonneg,?_⟩
  intro u f hf hrep hweak x hx
  let v := restrictCLM hU.measurableSet hUΩ u
  have hbase : (wkpBaseCoordinateCLM v : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) := by
    simpa only [wkpBaseCoordinateCLM,wkpCoordinateCLM_apply] using
      restrictCLM_apply_ae hU.measurableSet hUΩ u (baseIndex n 1)
  have hpde := matrix_weak_representative_classical_source U hU A a ha hArep
    0 v hweak f 0 hf (hrep.trans hbase.symm) continuousOn_const
    (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n U))
  have hzero : ∀ y ∈ U, Lop a f y = 0 := by
    simpa only [Pi.zero_apply,neg_eq_zero] using hpde
  have hJrep : (J u : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] f :=
    (restrictDerivLp_apply_ae hUΩ (wkpBaseCoordinateCLM u)).trans hrep.symm
  calc
    _ ≤ B*‖J u‖ := hjet (J u) f hf hJrep hzero x hx
    _ ≤ B*(‖J‖*‖u‖) := mul_le_mul_of_nonneg_left (J.le_opNorm u) hB
    _ = (B*‖J‖)*‖u‖ := by ring

 theorem exists_matrix_restrictedState_finiteJet_bound
    (Ω : Opens E) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : WkpSpaceOn n 1 2 (Ω : Set E)) (f : E → ℝ),
      ContDiffOn ℝ ∞ f U →
      f =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) →
      IsInteriorWeakDivergenceSolution A 0 (restrictCLM hU.measurableSet hUΩ u) →
      ∀ r ≤ m+1, ∀ x ∈ L, ‖iteratedFDeriv ℝ r f x‖ ≤ B*‖u‖ := by
  choose B hB hbound using (fun i : Fin (m+2) =>
    exists_matrix_restrictedState_jet_bound Ω hn U hU hUΩ A a ha hArep hpos L hL hLU i)
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro u f hf hrep hweak r hr x hx
  let i : Fin (m+2) := ⟨r,by omega⟩
  have hi : B i ≤ ∑ j : Fin (m+2), B j :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  exact (hbound i u f hf hrep hweak x hx).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg u))

 theorem exists_matrix_restrictedState_cutoffError_bound
    (Ω : Opens E) (hn : 0 < n) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : WkpSpaceOn n 1 2 (Ω : Set E))
      (b : E → ℝ), ContDiff ℝ ∞ b →
      b =ᵐ[SobolevSpace.domainMeasure n U] (wkpBaseCoordinateCLM u : E → ℝ) →
      IsInteriorWeakDivergenceSolution A 0 (restrictCLM hU.measurableSet hUΩ u) →
      ∀ r ≤ m, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ r (matrixCutoffError a χ b) x‖ ≤ C*‖u‖ := by
  obtain ⟨B,hB,hjet⟩ := exists_matrix_restrictedState_finiteJet_bound
    Ω hn U hU hUΩ A a (fun i j => (ha i j).contDiffOn) hArep hpos L hL hLU m
  choose C hC herror using (fun i : Fin (m+1) =>
    exists_matrixCutoffError_compact_jet_bound L hL a ha χ hχ i)
  refine ⟨(∑ i, C i)*B,mul_nonneg (Finset.sum_nonneg (fun i _ => hC i)) hB,?_⟩
  intro u b hb hrep hweak r hr x hx
  let i : Fin (m+1) := ⟨r,by omega⟩
  have hi : C i ≤ ∑ j : Fin (m+1), C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hM : 0 ≤ B*‖u‖ := mul_nonneg hB (norm_nonneg u)
  have hlocal : ∀ j ≤ r+1, ‖iteratedFDeriv ℝ j b x‖ ≤ B*‖u‖ := by
    intro j hj
    exact hjet u b hb.contDiffOn hrep hweak j (by omega) x hx
  calc
    _ ≤ C i * (B*‖u‖) := herror i b hb (B*‖u‖) hM x hx hlocal
    _ ≤ (∑ j : Fin (m+1), C j) * (B*‖u‖) := mul_le_mul_of_nonneg_right hi hM
    _ = ((∑ j : Fin (m+1), C j)*B)*‖u‖ := by ring


end WeightedCalderon.DistributionRegularity
end
