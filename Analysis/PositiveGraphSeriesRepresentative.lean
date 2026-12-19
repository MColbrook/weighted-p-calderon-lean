module

public import PositiveGraphSeriesMask
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Actual H10 graph of the positive countable mask times a scalar field

Each compact cutoff product already has a true H10 graph. The explicit
weighted graph series converges in that complete space with norm at most
two. Its L2 base is identified a.e. with the literal mask times the original
field by Mathlib's actual pointwise Lp-series theorem. No derivative graph
of an assumed infinite smooth mask is supplied.
Author: Codex AI; reuse Mathlib Lp summation and
PDEAtlas's actual native H10 graph/base operator.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem exists_H10_positive_series_product {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : ℕ → ℝ) (η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1)
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℕ → Wkp0SpaceOn n 1 2 Ω) (hT : ∀ i, ‖T i‖ ≤ B i)
    (hbase : ∀ i, (baseCoordCLM (T i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => η i x * a x) :
    ∃ W : Wkp0SpaceOn n 1 2 Ω, ‖W‖ ≤ 2 ∧
      (baseCoordCLM W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => compactnessSeriesMask B η x * a x := by
  let w := compactnessSeriesWeight B
  let Z := fun i => w i • T i
  obtain ⟨hsum, hnorm⟩ := weighted_graph_series_summable_and_norm_le_two B T hT
  let W : Wkp0SpaceOn n 1 2 Ω := ∑' i, Z i
  let J : Wkp0SpaceOn n 1 2 Ω →L[ℝ] DerivLp n 2 Ω := baseCoordCLM
  have hnormZ i : ‖Z i‖ ≤ (1 / 2 : ℝ) ^ i := by
    change ‖compactnessSeriesWeight B i • T i‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (compactnessSeriesWeight_pos B i)]
    exact (mul_le_mul_of_nonneg_left (hT i) (compactnessSeriesWeight_pos B i).le).trans
      (compactnessSeriesWeight_mul_budget_le_geometric B i)
  have hnormJ i : ‖J (Z i)‖ ≤ ‖J‖ * (1 / 2 : ℝ) ^ i :=
    (J.le_opNorm (Z i)).trans (mul_le_mul_of_nonneg_left (hnormZ i) (norm_nonneg J))
  have hsumNormJ : Summable (fun i => ‖J (Z i)‖) :=
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖J‖).of_norm_bounded
      (fun i => by rw [norm_norm]; exact hnormJ i)
  have hfinite : (∑' i, ‖J (Z i)‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hsumNormJ
  have hmap : J W = ∑' i, J (Z i) := J.map_tsum hsum
  have hrep i : (J (Z i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => (w i * η i x) * a x := by
    have hm : J (Z i) = w i • J (T i) := J.map_smul (w i) (T i)
    rw [hm]
    filter_upwards [Lp.coeFn_smul (w i) (J (T i)), hbase i] with x hx hbx
    rw [hx, Pi.smul_apply, smul_eq_mul, hbx]
    ring
  refine ⟨W, hnorm, ?_⟩
  have hLp := Lp.coeFn_tsum hfinite
  filter_upwards [hLp, ae_all_iff.mpr hrep] with x hx hrepx
  change J W x = _
  rw [hmap, hx]
  simp_rw [hrepx]
  exact tsum_mul_right


end WeightedCalderon.CriticalRegularity
