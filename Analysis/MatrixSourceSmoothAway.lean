module

public import MatrixAnnularSobolev
public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.Interior
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! ONE actual smooth scalar representative of the generic unshifted matrix
source solution away from its compact source. Rough L2 data are allowed.
All finite regularity is derived from the genuine source equation and interior
ellipticity; actual Morrey representatives and continuity/AE coherence construct
one infinity representative. No smooth-reading or native inverse certificate.
AI-author Codex AI; pinned PDEAtlas interior Morrey and
local-representative coherence (Apache-2.0) are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrixSource_exists_smooth_awaySource
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (U V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (hUΩ : U ⊆ (Ω : Set E)) (hKU : Disjoint (K : Set E) U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (F : SourceBanach.supportedL2Subspace
      (SobolevSpace.domainMeasure n (Ω : Set E)) (K : Set E)) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f V ∧
      f =ᵐ[SobolevSpace.domainMeasure n V]
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  apply MeasureTheory.exists_contDiffOn_ae_eq_of_forall_nat (μ := volume)
    hV (subset_refl V) subset_closure
  intro k
  let q := k+n+2
  obtain ⟨L,hL,_hB⟩ := matrixSource_exists_awaySource_sobolev_operator
    Ω hn hΩb A hA a ha hArep K U V hU hV hUΩ hKU hVc hVU q
  have hm : k+1+n/2 ≤ q+2 := by
    have hdiv : n/2 ≤ n := Nat.div_le_self n 2
    dsimp only [q]
    omega
  obtain ⟨f,hf,hrep⟩ := SobolevSpace.GraphSpace.exists_contDiffAt_representative_of_order
    hn hV (L F) hm
  refine ⟨f,(fun x hx => (hf x hx).contDiffWithinAt),?_⟩
  have hUrep :
      (wkpBaseCoordinateCLM
        (restrictCLM hU.measurableSet hUΩ
          ((matrixDirichletSource hn hΩb A hA F.val).val)) : E → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n U]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA F.val).val) : E → ℝ) := by
    simpa only [wkpBaseCoordinateCLM,wkpCoordinateCLM_apply] using
      (restrictCLM_apply_ae hU.measurableSet hUΩ
        ((matrixDirichletSource hn hΩb A hA F.val).val) (baseIndex n 1))
  filter_upwards [hrep,
    restrictDerivLp_apply_ae (subset_closure.trans hVU)
      (wkpBaseCoordinateCLM
        (restrictCLM hU.measurableSet hUΩ
          ((matrixDirichletSource hn hΩb A hA F.val).val))),
    ae_mono (domainMeasure_le (subset_closure.trans hVU)) hUrep] with x hx hres hsrc
  have hv := congrArg (fun z : DerivLp n 2 V => z x) (hL F)
  exact hx.trans (hv.trans (hres.trans hsrc))


end WeightedCalderon.DistributionRegularity
end
