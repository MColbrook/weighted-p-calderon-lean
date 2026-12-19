module

public import MatrixSourceAnnularJets
public import MatrixCutoffJetBounds

/-! True uniform finite-jet and cutoff-error bounds for the constructed matrix
Dirichlet inverse with rough compact L2 source. The error is controlled on the
actual compact separated annulus by the ORIGINAL source norm. All constants
precede every source/state/point. No norm estimate or desired smooth state is
supplied as a certificate; the representative conditions are literal AE data,
and previous theorems construct such representatives where required.
AI-author Codex AI; reuses the actual generic elliptic and
finite-product estimates with their preserved upstream attribution. -/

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

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_matrixSource_awaySource_finiteJet_bound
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
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (F : SourceBanach.supportedL2Subspace
          (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E))
        (f : E → ℝ), ContDiffOn ℝ ∞ f U →
        f =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) →
        ∀ r ≤ m+1, ∀ x ∈ L, ‖iteratedFDeriv ℝ r f x‖ ≤ B*‖F‖ := by
  choose B hB hbound using (fun i : Fin (m+2) =>
    exists_matrixSource_awaySource_jet_bound Ω hn hΩb A hA a ha hArep K U hU hUΩ
      hKU hpos L hL hLU (i : ℕ))
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro F f hf hrep r hr x hx
  let i : Fin (m+2) := ⟨r,by omega⟩
  have hi : B i ≤ ∑ j : Fin (m+2), B j :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  exact (hbound i F f hf hrep x hx).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg F))

 theorem exists_matrixSource_cutoffError_jet_bound
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (U : Set E) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : SourceBanach.supportedL2Subspace
          (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E))
        (b : E → ℝ), ContDiff ℝ ∞ b →
        b =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) →
        ∀ r ≤ m, ∀ x ∈ L,
          ‖iteratedFDeriv ℝ r (matrixCutoffError a χ b) x‖ ≤ C*‖F‖ := by
  obtain ⟨B,hB,hjet⟩ := exists_matrixSource_awaySource_finiteJet_bound
    Ω hn hΩb A hA a (fun i j => (ha i j).contDiffOn) hArep
    K U hU hUΩ hKU hpos L hL hLU m
  choose C hC herror using (fun i : Fin (m+1) =>
    exists_matrixCutoffError_compact_jet_bound L hL a ha χ hχ (i : ℕ))
  refine ⟨(∑ i, C i)*B,mul_nonneg (Finset.sum_nonneg (fun i _ => hC i)) hB,?_⟩
  intro F b hb hrep r hr x hx
  let i : Fin (m+1) := ⟨r,by omega⟩
  have hi : C i ≤ ∑ j : Fin (m+1), C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hM : 0 ≤ B*‖F‖ := mul_nonneg hB (norm_nonneg F)
  have hlocal : ∀ j ≤ r+1, ‖iteratedFDeriv ℝ j b x‖ ≤ B*‖F‖ := by
    intro j hj
    exact hjet F b hb.contDiffOn hrep j (by omega) x hx
  calc
    _ ≤ C i * (B*‖F‖) := herror i b hb (B*‖F‖) hM x hx hlocal
    _ ≤ (∑ j : Fin (m+1), C j) * (B*‖F‖) :=
      mul_le_mul_of_nonneg_right hi hM
    _ = ((∑ j : Fin (m+1), C j)*B)*‖F‖ := by ring


end WeightedCalderon.DistributionRegularity
end
