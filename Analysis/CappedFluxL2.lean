module

public import CappedUniformStructure
public import SmoothWeightGlobalExtension
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient

/-!
# Actual L2 flux and logarithmic-weight forcing of an arbitrary H1 state

The globally Lipschitz capped flux constructs a genuine vector L2 class from
an arbitrary vector L2 field. A smooth compact logarithmic coefficient has
a proved bounded gradient, so its true inner-product forcing is also L2.
The unknown is only its actual H1 graph; no continuous gradient or H2 seed
is an input. This supplies actual forcing data for the weak H2 theorem.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem cappedFlux_memLp (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    {G : α → E} (hG : MemLp G 2 μ) :
    MemLp (fun x => cappedRegularizedFlux p 1 ε L (G x)) 2 μ := by
  apply (hG.norm.const_mul ((cappedUpperConstant p 1 ε L).toNNReal : ℝ)).mono'
    ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
  exact Eventually.of_forall (fun x => cappedRegularizedFlux_linear_growth p 1 ε L hp (by norm_num) hε hL (G x))

def cappedFluxLp (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (G : Lp E 2 μ) : Lp E 2 μ :=
  (cappedFlux_memLp p ε L hp hε hL (Lp.memLp G)).toLp (fun x => cappedRegularizedFlux p 1 ε L (G x))

theorem cappedFluxLp_ae (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (G : Lp E 2 μ) :
    (cappedFluxLp p ε L hp hε hL G : α → E) =ᵐ[μ] fun x => cappedRegularizedFlux p 1 ε L (G x) :=
  MemLp.coeFn_toLp _

theorem norm_cappedFluxLp_le (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (G : Lp E 2 μ) :
    ‖cappedFluxLp p ε L hp hε hL G‖ ≤ (cappedUpperConstant p 1 ε L).toNNReal * ‖G‖ := by
  let C : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have h : ‖cappedFluxLp p ε L hp hε hL G‖ ≤ ‖C • G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cappedFluxLp_ae p ε L hp hε hL G, Lp.coeFn_smul C G] with x hx hsmul
    rw [hx, hsmul]
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact cappedRegularizedFlux_linear_growth p 1 ε L hp (by norm_num) hε hL (G x)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

theorem inner_memLp_two_of_bounded_right {A B : α → E} (hA : MemLp A 2 μ)
    (hB : AEStronglyMeasurable B μ) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ᵐ x ∂μ, ‖B x‖ ≤ D) : MemLp (fun x => ⟪A x, B x⟫_ℝ) 2 μ := by
  apply (hA.norm.const_mul D).mono' (hA.aestronglyMeasurable.inner hB)
  filter_upwards [hbound] with x hx
  exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (A x)])

theorem exists_capped_log_forcing_L2 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω) :
    ∃ f : DerivLp n 2 Ω, (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x), gradient b x⟫_ℝ := by
  have hb' : ContDiff ℝ ∞ b := hb
  obtain ⟨_, D, _, hD, hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb' hbc
  have hgb : Continuous (gradient b) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ b x))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hb.continuous_fderiv (by simp))
  have hf := inner_memLp_two_of_bounded_right
    (cappedFlux_memLp p ε L hp hε hL (Lp.memLp (wkpGradientCLM U))) hgb.aestronglyMeasurable D hD
      (Eventually.of_forall (fun x => (hbound x).2))
  exact ⟨hf.toLp _, MemLp.coeFn_toLp _⟩


end WeightedCalderon.CriticalRegularity
