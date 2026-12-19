module

public import MatrixSourceSmoothTest

/-! A true native H1 homogeneous matrix weak solution has one genuinely smooth
representative on every relatively compact interior open set. All finite
Sobolev orders are derived from the ACTUAL equation, then real Morrey and AE
coherence construct one infinity representative. No smooth-reading certificate.
AI-author Codex AI; pinned PDEAtlas actual higher elliptic
regularity/Morrey/coherence (Apache-2.0) and Mathlib calculus are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem nativeH1_harmonic_exists_smooth_on
    (Ω : Opens E) (hn : 0 < n)
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (u : WkpSpaceOn n 1 2 (Ω : Set E))
    (hu : IsInteriorWeakDivergenceSolution A 0 u)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E)) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f V ∧
      f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM u : E → ℝ) := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  apply MeasureTheory.exists_contDiffOn_ae_eq_of_forall_nat (μ := volume)
    hV (subset_refl V) subset_closure
  intro k
  let q := k+n+2
  have hfull : IsInteriorWeakFullDivergenceSolution A 0 0
      (wkpBaseCoordinateCLM (0 : WkpSpaceOn n q 2 (Ω : Set E))) u := by
    rw [native_full_zero_iff_principal]
    simpa only [map_zero] using hu
  obtain ⟨W,hW⟩ := exists_interior_higherOrder_of_contDiffOn q Ω.isOpen A 0 0 a 0 0
    (fun i j => (ha i j).of_le (by simp))
    (fun i => contDiffOn_const) contDiffOn_const hArep
    (fun i => Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
    (Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
    hA 0 u hfull hV hVc hVΩ
  have hm : k+1+n/2 ≤ q+2 := by
    have hdiv : n/2 ≤ n := Nat.div_le_self n 2
    dsimp only [q]
    omega
  obtain ⟨f,hf,hrep⟩ :=
    SobolevSpace.GraphSpace.exists_contDiffAt_representative_of_order hn hV W hm
  refine ⟨f,(fun x hx => (hf x hx).contDiffWithinAt),?_⟩
  filter_upwards [hrep,
    restrictDerivLp_apply_ae (subset_closure.trans hVΩ) (wkpBaseCoordinateCLM u)]
      with x hx hres
  have hv := congrArg (fun z : DerivLp n 2 V => z x) hW
  exact hx.trans (hv.trans hres)


end WeightedCalderon.DistributionRegularity
end
