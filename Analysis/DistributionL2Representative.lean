module

public import BoundedFactorExtension
public import Proof.ReleasedAnalysis.TauCeti.Analysis.Sobolev.TestFunctionLp
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A genuinely L2-bounded distribution has a constructed actual L2
representative and equals its native function distribution. The bound is an
explicit hypothesis of this functional-analysis lemma; the elliptic annulus
argument must derive it before applying this lemma. No desired representative
or distributional elliptic regularity certificate is an input.
AI-author Codex AI. The true L2 test map/Riesz integral proof
adapts pinned Tau Ceti TestFunctionLp (Apache-2.0) in OpenAICalderon's selected
BSD-3-Clause release layout. Mathlib Hahn--Banach/Riesz/ofFun is Apache-2.0. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions ENNReal NNReal InnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_distribution_L2_representative
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (C : ℝ≥0)
    (hbound : ∀ φ : 𝓓(Ω,ℝ),
      ‖T φ‖ ≤ (C : ℝ) * ‖testFunctionLp (mu := volume) 2 φ‖) :
    ∃ u : Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E)), ‖u‖ ≤ (C : ℝ) ∧
      ∀ φ : 𝓓(Ω,ℝ),
        Integrable (fun x => u x * φ x) ((volume : Measure E).restrict (Ω : Set E)) ∧
        T φ = ∫ x in Ω, u x * φ x := by
  let J : 𝓓(Ω,ℝ) →ₗ[ℝ] Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E)) :=
    { toFun := testFunctionLp 2
      map_add' := testFunctionLp_add 2
      map_smul' := by
        intro r φ
        simpa only [RingHom.id_apply] using (testFunctionLp_smul (mu := volume) 2 r φ) }
  obtain ⟨ℓ,hℓ,hNorm⟩ := exists_bounded_factor_extension
    J T.toLinearMap C (by intro φ; exact hbound φ)
  let u := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E)))).symm ℓ
  refine ⟨u,?_,fun φ => ⟨?_,?_⟩⟩
  · exact ((InnerProductSpace.toDual ℝ _).symm.norm_map ℓ).le.trans hNorm
  · exact (Lp.memLp u).integrable_mul (memLp_testFunction 2 φ)
  · calc
      T φ = ℓ (J φ) := (hℓ φ).symm
      _ = ⟪u,J φ⟫_ℝ := by
        dsimp only [u]
        rw [InnerProductSpace.toDual_symm_apply]
      _ = ∫ x in Ω, u x * φ x := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        change ⟪u x,testFunctionLp (mu := volume) 2 φ x⟫_ℝ = u x * φ x
        rw [hx]
        simp only [RCLike.inner_apply,conj_trivial,mul_comm]

theorem exists_distribution_L2_native
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (C : ℝ≥0)
    (hbound : ∀ φ : 𝓓(Ω,ℝ),
      ‖T φ‖ ≤ (C : ℝ) * ‖testFunctionLp (mu := volume) 2 φ‖) :
    ∃ u : Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E)), ‖u‖ ≤ (C : ℝ) ∧
      T = Distribution.ofFun Ω (u : E → ℝ) ((volume : Measure E).restrict (Ω : Set E)) ⊤ := by
  obtain ⟨u,hu,hrep⟩ := exists_distribution_L2_representative Ω T C hbound
  refine ⟨u,hu,?_⟩
  have hloc : LocallyIntegrableOn (u : E → ℝ) Ω ((volume : Measure E).restrict (Ω : Set E)) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  ext φ
  rw [Distribution.ofFun_apply hloc]
  simpa only [smul_eq_mul,mul_comm] using (hrep φ).2


end WeightedCalderon.DistributionRegularity
end
