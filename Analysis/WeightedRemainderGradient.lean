module

public import TensorInverseSquareRoot
public import FluxDifferenceBounds
public import WeightedGradientSpace

/-!
# Actual supporting-plane gradients in weighted coordinates

On the regular set the actual nonlinear supporting-plane coefficient can
be paired with the actual `A^(1/2)b` vector. The coefficient below is
constructed from the genuine inverse square root. Its pointwise limit,
symmetry, and measurability are proved from the actual flux derivative.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tensorInverseSqrt_apply (p γ : ℝ) (a v : E) :
    tensorInverseSqrt p γ a v = (Real.sqrt (γ * ‖a‖ ^ (p - 2)))⁻¹ •
      (v + (((Real.sqrt (p - 1))⁻¹ - 1) * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a) := by
  rw [tensorInverseSqrt, smul_apply, radialAdjust_apply]

theorem tensorInverseSqrt_symmetric (p γ : ℝ) (a v w : E) :
    ⟪v, tensorInverseSqrt p γ a w⟫_ℝ = ⟪tensorInverseSqrt p γ a v, w⟫_ℝ := by
  rw [tensorInverseSqrt_apply, tensorInverseSqrt_apply]
  simp only [inner_smul_right, real_inner_smul_left, inner_add_right, inner_add_left]
  rw [show ⟪v, a⟫_ℝ = ⟪a, v⟫_ℝ from real_inner_comm _ _]
  ring

def weightedRemainderGradient (p γ t : ℝ) (a c : E) : E :=
  tensorInverseSqrt p γ a (secondRemainderGradient p γ t a c)

theorem weightedRemainderGradient_pairing (p γ t : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a b c : E) (ha : a ≠ 0) :
    ⟪tensorSqrt p γ a b, weightedRemainderGradient p γ t a c⟫_ℝ =
      ⟪b, secondRemainderGradient p γ t a c⟫_ℝ := by
  rw [weightedRemainderGradient, ← tensorSqrt_symmetric,
    tensorSqrt_inverseSqrt p γ hp hγ a _ ha]

theorem secondRemainder_weighted_supporting_plane (p γ t : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (ht : t ≠ 0) (a b c : E) (ha : a ≠ 0) :
    secondRemainder p γ t a c +
      ⟪tensorSqrt p γ a (b - c), weightedRemainderGradient p γ t a c⟫_ℝ ≤
        secondRemainder p γ t a b := by
  rw [weightedRemainderGradient_pairing p γ t hp hγ a (b - c) c ha]
  exact secondRemainder_supporting_plane p γ t hp hγ ht a b c

theorem tendsto_weightedRemainderGradient (p γ : ℝ) (hp : 1 < p) (hγ : 0 < γ)
    (a c : E) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => weightedRemainderGradient p γ t a c)
      (𝓝[≠] 0) (𝓝 ((2 : ℝ) • tensorSqrt p γ a c)) := by
  have h := ((tensorInverseSqrt p γ a).continuous.tendsto
    ((2 : ℝ) • fluxDerivative p γ a c)).comp
      (tendsto_secondRemainderGradient p γ a c ha)
  have hvalue : tensorInverseSqrt p γ a ((2 : ℝ) • fluxDerivative p γ a c) =
      (2 : ℝ) • tensorSqrt p γ a c := by
    rw [map_smul, ← tensorSqrt_square p γ hp hγ.le a c,
      tensorInverseSqrt_sqrt p γ hp hγ a _ ha]
  simpa only [Function.comp_def, weightedRemainderGradient, hvalue] using h

/-- A finite uniform majorant on an actual regular localisation. This is
used only on sets with explicit bounds, rather than assuming a global
lower bound for the background gradient. -/
theorem weightedRemainderGradient_norm_le_local (p γ t c C δ M : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hδ : 0 < δ) (hM : 0 < M)
    (hγlo : c ≤ γ) (hγhi : γ ≤ C) (ht : t ≠ 0) (_ht1 : |t| ≤ 1)
    (a b : E) (halo : δ ≤ ‖a‖) (hahi : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hsmall : |t| * M < δ) :
    ‖weightedRemainderGradient p γ t a b‖ ≤
      (Real.sqrt (c * δ ^ (p - 2)))⁻¹ *
        (2 * C * (1 + |p - 2|) * (2 * M) ^ (p - 2) * M) := by
  have hγ : 0 < γ := lt_of_lt_of_le hc hγlo
  have hC : 0 ≤ C := (lt_of_lt_of_le hγ hγhi).le
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδ halo))
  have hpowlo : δ ^ (p - 2) ≤ ‖a‖ ^ (p - 2) :=
    Real.rpow_le_rpow hδ.le halo (sub_nonneg.mpr hp)
  have hweight : c * δ ^ (p - 2) ≤ γ * ‖a‖ ^ (p - 2) :=
    mul_le_mul hγlo hpowlo (Real.rpow_nonneg hδ.le _) hγ.le
  have hrootlo : 0 < Real.sqrt (c * δ ^ (p - 2)) :=
    Real.sqrt_pos.2 (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hroots := Real.sqrt_le_sqrt hweight
  have hroot : 0 < Real.sqrt (γ * ‖a‖ ^ (p - 2)) := lt_of_lt_of_le hrootlo hroots
  have hinv : (Real.sqrt (γ * ‖a‖ ^ (p - 2)))⁻¹ ≤
      (Real.sqrt (c * δ ^ (p - 2)))⁻¹ := (inv_le_inv₀ hroot hrootlo).mpr hroots
  have hsmall' : |t| * ‖b‖ < ‖a‖ := by
    have hprod := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
    linarith
  have hR : ‖a‖ + |t| * ‖b‖ ≤ 2 * M := by
    nlinarith [abs_nonneg t, norm_nonneg b]
  have hpow : (‖a‖ + |t| * ‖b‖) ^ (p - 2) ≤ (2 * M) ^ (p - 2) :=
    Real.rpow_le_rpow (by positivity) hR (sub_nonneg.mpr hp)
  have hgrad := secondRemainderGradient_norm_le_regular p γ t hp hγ.le ht a b hsmall'
  have hscalar : 0 ≤ 2 * C * (1 + |p - 2|) := by positivity
  have hgradbound : ‖secondRemainderGradient p γ t a b‖ ≤
      2 * C * (1 + |p - 2|) * (2 * M) ^ (p - 2) * M := by
    calc
      _ ≤ 2 * γ * (1 + |p - 2|) * (‖a‖ + |t| * ‖b‖) ^ (p - 2) * ‖b‖ := hgrad
      _ ≤ 2 * C * (1 + |p - 2|) * (‖a‖ + |t| * ‖b‖) ^ (p - 2) * ‖b‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγhi (by norm_num))
              (by positivity)) (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow hscalar) hb
        (norm_nonneg _) (mul_nonneg hscalar (Real.rpow_nonneg (by positivity) _))
  exact (tensorInverseSqrt_norm_le p γ hp hγ a _ ha).trans
    (mul_le_mul hinv hgradbound (norm_nonneg _) (inv_nonneg.mpr hrootlo.le))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem secondRemainderGradient_aestronglyMeasurable (p t : ℝ)
    (γ : X → ℝ) (a c : X → E) (hγ : AEStronglyMeasurable γ μ)
    (ha : AEStronglyMeasurable a μ) (hc : AEStronglyMeasurable c μ) :
    AEStronglyMeasurable (fun x => secondRemainderGradient p (γ x) t (a x) (c x)) μ := by
  have hshift := flux_aestronglyMeasurable p γ (fun x => a x + t • c x)
    hγ (ha.add (hc.const_smul t))
  have hbase := flux_aestronglyMeasurable p γ a hγ ha
  apply ((hshift.sub hbase).const_smul (2 / t)).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [secondRemainderGradient, Pi.smul_apply, Pi.sub_apply]

theorem tensorInverseSqrt_aestronglyMeasurable (p : ℝ) (γ : X → ℝ) (a b : X → E)
    (hγ : AEStronglyMeasurable γ μ) (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => tensorInverseSqrt p (γ x) (a x) (b x)) μ := by
  have hroot : AEStronglyMeasurable (fun x => (Real.sqrt (γ x * ‖a x‖ ^ (p - 2)))⁻¹) μ :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (hγ.aemeasurable.mul (ha.norm.aemeasurable.pow_const (p - 2)))).inv).aestronglyMeasurable
  have hcoeff : AEStronglyMeasurable
      (fun x => (((Real.sqrt (p - 1))⁻¹ - 1) * ⟪a x, b x⟫_ℝ) / ‖a x‖ ^ 2) μ :=
    ((aemeasurable_const.mul (ha.inner hb).aemeasurable).div
      (ha.norm.aemeasurable.pow_const (2 : ℕ))).aestronglyMeasurable
  apply (hroot.smul (hb.add (hcoeff.smul ha))).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [tensorInverseSqrt_apply, Pi.smul_apply', Pi.add_apply]

theorem weightedRemainderGradient_aestronglyMeasurable (p t : ℝ)
    (γ : X → ℝ) (a c : X → E) (hγ : AEStronglyMeasurable γ μ)
    (ha : AEStronglyMeasurable a μ) (hc : AEStronglyMeasurable c μ) :
    AEStronglyMeasurable (fun x => weightedRemainderGradient p (γ x) t (a x) (c x)) μ :=
  tensorInverseSqrt_aestronglyMeasurable p γ a _ hγ ha
    (secondRemainderGradient_aestronglyMeasurable p t γ a c hγ ha hc)

end WeightedCalderon

end
