module

public import MatrixSourceClassical

/-! Actual uniform annular source-to-jet bounds for the genuine generic matrix
Dirichlet inverse. The source is rough L2 with actual compact support; its true
weak equation restricts to zero on the separated open set. Classical gradient
identification proves the homogeneous equation, and genuine compact interior
jet bounds plus the bounded original inverse give one constant before all data.
AI-author Codex AI; prior PDEAtlas/Mathlib and attributed
OpenAICalderon estimates are reused through the checked generic bridges. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open CalderonN CalderonN.Elliptic

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_matrixSource_awaySource_jet_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : SourceBanach.supportedL2Subspace
          (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E))
        (f : E → ℝ), ContDiffOn ℝ ∞ f U →
        f =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) →
        ∀ x ∈ L, ‖iteratedFDeriv ℝ k f x‖ ≤ C*‖F‖ := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  let S := matrixDirichletSource hn hΩb A hA
  let B0 : DerivLp n 2 (Ω : Set E) →L[ℝ] DerivLp n 2 U :=
    (restrictDerivLp hUΩ).comp
      (wkpBaseCoordinateCLM.comp (h10SubtypeL.comp S))
  obtain ⟨B,hB,hjet⟩ := exists_matrix_interior_jet_bound U hU a
    (fun i j => (ha i j).mono hUΩ) hpos L hL hLU k
  refine ⟨B*‖B0‖,mul_nonneg hB (norm_nonneg _),?_⟩
  intro F f hf hrep x hx
  let u := (S F.val).val
  let v := restrictCLM hU.measurableSet hUΩ u
  have hbase : (wkpBaseCoordinateCLM v : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U]
        (wkpBaseCoordinateCLM u : E → ℝ) := by
    simpa only [wkpBaseCoordinateCLM,wkpCoordinateCLM_apply] using
      (restrictCLM_apply_ae hU.measurableSet hUΩ u (baseIndex n 1))
  have heq := (matrixDirichletSource_interiorWeak Ω hn hΩb A hA F.val).restrict
    hU hUΩ
  rw [matrixSource_restrict_zero Ω K U hU hUΩ hKU F] at heq
  have hpde := matrix_weak_representative_classical_source U hU
    (fun i j => restrictDerivLp hUΩ (A i j)) a
    (fun i j => (ha i j).mono hUΩ)
    (fun i j => (restrictDerivLp_apply_ae hUΩ (A i j)).trans
      (ae_mono (domainMeasure_le hUΩ) (hArep i j)))
    0 v heq f 0 hf (hrep.trans hbase.symm) continuousOn_const
    (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n U))
  have hzero : ∀ y ∈ U, Lop a f y = 0 := by
    simpa only [Pi.zero_apply,neg_eq_zero] using hpde
  have hg : (B0 F.val : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U] f := by
    exact (restrictDerivLp_apply_ae hUΩ (wkpBaseCoordinateCLM u)).trans hrep.symm
  calc
    _ ≤ B*‖B0 F.val‖ := hjet (B0 F.val) f hf hg hzero x hx
    _ ≤ B*(‖B0‖*‖F‖) := mul_le_mul_of_nonneg_left (B0.le_opNorm F.val) hB
    _ = (B*‖B0‖)*‖F‖ := by ring


end WeightedCalderon.DistributionRegularity
end
