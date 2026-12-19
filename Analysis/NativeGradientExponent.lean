module

public import PDE.Spaces.Sobolev.Approximation.Mollification.WeakDerivatives
public import PDE.Spaces.Sobolev.Approximation.Mollification.LpApproximation
public import PDE.Spaces.Sobolev.Inequalities.Poincare.FiniteExponent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PDE.Analysis.FunctionalSpaces.Poincare
public import PDE.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.Global

/-!
# Higher scalar integrability from actual weak derivatives

A compactly supported L2 function whose genuine first weak derivatives
belong to a finite Lq space belongs to Lq itself, for every q>=1 in
Euclidean dimension at least two. The base Lq membership is a conclusion.

Use actual positive-scale mollification, one compact support set,
the kernel-checked bounded-support Poincare estimate, actual weak
derivative/convolution commutation, Young contraction and Fatou.
The common-support argument is adapted from PDEAtlas Team's
Mollification.FiniteJets, with attribution under Apache-2.0.
All other reused Sobolev proofs are from the pinned PDEAtlas Team
development and Mathlib. New assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace
open PDE (partialDeriv iteratedPartialDeriv)
open scoped ENNReal Topology Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem memLp_of_compactSupport_weak_gradient {n : ℕ} (hn : 2 ≤ n)
    (q : NNReal) (hq : 1 ≤ q) [Fact (1 ≤ (q : ENNReal))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i, MemLp (g i) q volume)
    (hw : ∀ i, HasWeakDerivativeOn (n := n) univ [i] f (g i)) :
    MemLp f q volume := by
  classical
  let μ : Approximation.Mollifier n := default
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεle (j : ℕ) : ε j ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hε0 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j => Approximation.mollify μ (ε j) f
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hv (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v j) :=
    Approximation.mollify_contDiff_of_pos μ (hεpos j) f hfloc
  obtain ⟨R₀,hR₀⟩ := μ.compactSupport.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hR : tsupport μ.ρ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R + tsupport f
  have hK : IsCompact K := (isCompact_closedBall _ _).add hfc.isCompact
  have hvK (j : ℕ) : tsupport (v j) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    apply (Approximation.support_mollify_subset_closedBall_add_support μ (hεpos j) hR f).trans
    apply add_subset_add _ (subset_tsupport f)
    exact closedBall_subset_closedBall
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hεle j) (le_max_right R₀ 0))
  have hvc (j : ℕ) : HasCompactSupport (v j) :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans (hvK j))
  obtain ⟨C,hC⟩ := MeasureTheory.exists_eLpNorm_le_eLpNorm_fderiv_of_bounded_support
    (F := ℝ) (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (by simpa using (show 1 < n by omega)) hK.isBounded hq
  have hc (j : ℕ) (i : Fin n) :
      (fun x => partialDeriv i (v j) x) = Approximation.mollify μ (ε j) (g i) := by
    simpa only [v, iteratedPartialDeriv] using
      Approximation.iteratedPartialDeriv_mollify_eq_mollify_of_hasWeakDerivative_univ
        μ (hεpos j) (by simp) hfloc (hw i)
  let B : ENNReal := C * ∑ i : Fin n, eLpNorm (g i) q volume
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.sum_ne_top.mpr (fun i _ => (hg i).eLpNorm_ne_top)
  have hbound (j : ℕ) : eLpNorm (v j) q volume ≤ B := by
    have hv1 : ContDiff ℝ 1 (v j) := (hv j).of_le (by simp)
    calc
      eLpNorm (v j) q volume ≤ C * eLpNorm (fderiv ℝ (v j)) q volume :=
        hC (v j) hv1 ((subset_tsupport _).trans (hvK j))
      _ ≤ C * ∑ i : Fin n, eLpNorm (fun x => partialDeriv i (v j) x) q volume :=
        mul_le_mul le_rfl (Inequalities.eLpNorm_fderiv_le_sum_eLpNorm_partialDeriv hv1) bot_le bot_le
      _ ≤ B := by
        apply mul_le_mul le_rfl ?_ bot_le bot_le
        apply Finset.sum_le_sum
        intro i _
        rw [hc]
        exact Approximation.MollifyLp.eLpNorm_mollify_le μ (hεpos j) (by simp) (hg i)
  have hlim := Approximation.mollify_converges_Lp μ 2 (by norm_num)
    ε hεpos hε0 hf
  obtain ⟨φ,hφ,hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hlim).exists_seq_tendsto_ae
  have hfatou : eLpNorm f q volume ≤ B :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun j => hbound (φ j))
      (fun j => (hv (φ j)).continuous.aestronglyMeasurable)
      hf.aestronglyMeasurable hae
  exact hfatou.trans_lt (lt_top_iff_ne_top.mpr hB)

end WeightedCalderon.CriticalRegularity
