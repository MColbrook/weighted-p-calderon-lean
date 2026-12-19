module

public import WeightedProbeTests
public import ClosedScalarComposition
public import SuperquadraticGradientRepresentation

/-! A true maximum principle in every actual H1 readout of the weighted
completion. Dense actual smooth tests and a constructed smooth negative
probe imply strong vanishing of the probe embeddings from the genuine
nonpositive source pairing. The actual observation and two AE subsequences
then identify its scalar probe as zero. Neither a global H1 state, common
anchor, common noncritical lower band nor positivity certificate is used.
The input test inequality is a weak-equation consequence discharged by the
actual compact-source operator in the downstream theorem.
Reuse: actual test density and SmoothNegativeProbe, Codex AI
Codex AI, pinned Mathlib/PDEAtlas proofs and attributed
ClosedScalarComposition. New proof: Codex AI. -/

set_option autoImplicit false
set_option quotPrecheck false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem SobolevSpace.GraphSpace
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient ContDiff

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem local_readout_nonnegative_of_test_pairing
    (z : (M).toSubmodule)
    (hsource : ∀ φ : SmoothTest D.carrier, (∀ x, φ x ≤ 0) → ⟪z,e φ⟫_ℝ ≤ 0)
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V, 0 ≤ wkpBaseCoordinateCLM (I z) x := by
  obtain ⟨ψ,hψ,hψ0,hmono,hnonpos,hneg,_hLip,hbound⟩ := GreenSource.exists_normalized_negative_probe
  have hψsmooth : ContDiff ℝ ∞ ψ := hψ
  have hslope (t : ℝ) : 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1 :=
    ⟨hmono.deriv_nonneg,(le_abs_self _).trans (hbound t)⟩
  obtain ⟨φ,hφ⟩ := exists_weighted_test_approximation D C hp hC γ a hγm hγnonneg hγC ha z
  let w : ℕ → (M).toSubmodule := fun j ↦ e (smoothProbeTest D.carrier ψ hψsmooth hψ0 (φ j))
  have hwbound (j : ℕ) : ‖w j‖ ≤ ‖e (φ j)-z‖ :=
    norm_probe_le_error z (e (φ j)) (w j)
      (smoothProbeTest_energy_bound D C hp hC γ a hγm hγnonneg hγC ha
        ψ hψsmooth hψ0 hslope (φ j))
      (hsource (smoothProbeTest D.carrier ψ hψsmooth hψ0 (φ j)) (fun x ↦ hnonpos _))
  have herr : Tendsto (fun j ↦ ‖e (φ j)-z‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hφ.sub_const z).norm
  have hw : Tendsto w atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun j ↦ norm_nonneg _) hwbound herr)
  let B := wkpBaseCoordinateCLM.comp I
  have hrel (j : ℕ) : (fun x ↦ ψ (B (e (φ j)) x)) =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (B (w j) : Space (m+1) → ℝ) := by
    have hb : (B (e (φ j)) : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) V]
        (φ j : Space (m+1) → ℝ) := by
      change (wkpBaseCoordinateCLM (I (e (φ j))) : Space (m+1) → ℝ) =ᵐ[_] _
      rw [hi]
      exact testRestrictionFun_base D V (φ j)
    have hpw : (B (w j) : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) V]
        (fun x ↦ ψ (φ j x)) := by
      change (wkpBaseCoordinateCLM (I (e (smoothProbeTest D.carrier ψ hψsmooth hψ0 (φ j)))) :
        Space (m+1) → ℝ) =ᵐ[_] _
      rw [hi]
      exact testRestrictionFun_base D V (smoothProbeTest D.carrier ψ hψsmooth hψ0 (φ j))
    filter_upwards [hb,hpw] with x hx hy
    exact (congrArg ψ hx).trans hy.symm
  have hclosed := PointwiseClosed.ae_scalar_comp_of_tendsto_Lp ψ hψsmooth.continuous
    (fun j ↦ B (e (φ j))) (fun j ↦ B (w j)) (B z) (B 0)
    (B.continuous.tendsto z |>.comp hφ) (B.continuous.tendsto 0 |>.comp hw) hrel
  rw [map_zero] at hclosed
  filter_upwards [hclosed,Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure (m+1) V)] with x hx hx0
  by_contra hn
  have hlt : wkpBaseCoordinateCLM (I z) x < 0 := lt_of_not_ge hn
  exact (hneg _ hlt).ne (hx.trans hx0)

end WeightedCalderon.SuperquadraticSource
