module
public import CappedRelativeFluxScale
public import CappedWeightedH1Flux
public import Mathlib.MeasureTheory.Function.L2Space

/-! Actual normalized divergence-load CLASSES and bounds from ONLY the scalar
log and its FIRST gradient on the TRUE domain. One M precedes EVERY logarithm,
domain, amplitude, epsilon/cap and measurable unknown. No Hessian-log bound,
smooth ambient family extension, vector-load class or desired estimate is
assumed. The original sigma=(epsilon+mu^2)^((p-2)/2) is retained exactly.
Codex AI; actual normalized constitutive flux and Mathlib Lp construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_first_log_jet_uniform_normalized_capped_divergence_load
    {n : ℕ} (p B J0 J1 : ℝ) (hp : 1 < p) (hJ1 : 0 ≤ J1) :
    ∃ M : ℝ,0 ≤ M ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))),IsOpen V → Bornology.IsBounded V →
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      AEStronglyMeasurable g (domainMeasure n V) →
      (∀ᵐ x ∂domainMeasure n V,‖g x‖ ≤ μ) →
      ∃ F : Fin n → Fin n → DerivLp n 2 V,
        (∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n V] fun x =>
          Real.exp (b x)*gradient b x k*
            ((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L (g x)) i)) ∧
        ∀ k i,∀ᵐ x ∂domainMeasure n V,‖F k i x‖ ≤ M*μ := by
  obtain ⟨C,hC,hFlux⟩ := exists_uniform_normalized_capped_flux_bound
    (E := EuclideanSpace ℝ (Fin n)) p B hp
  let M := Real.exp J0*J1*C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro V hVO hV b hb hb0 hb1 μ ε L hμ hμB hε hL g hg hCap
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using
      hV.measure_lt_top (μ := volume)⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let a := fun x => (((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L (g x))
  let load := fun (k i : Fin n) x => Real.exp (b x)*
    ⟪gradient b x,EuclideanSpace.single k 1⟫_ℝ *
    ⟪a x,EuclideanSpace.single i 1⟫_ℝ
  have hA :=
    ((cappedRegularizedFlux_contDiff p 1 ε L hε hLp).continuous.comp_aestronglyMeasurable
      hg).const_smul ((((ε+μ^2)^((p-2)/2))⁻¹ : ℝ))
  have hGrad : AEStronglyMeasurable (gradient b) (domainMeasure n V) :=
    (PDE.Analysis.contDiff_top_gradient hb).continuous.aestronglyMeasurable
  have hMeas (k i : Fin n) : AEStronglyMeasurable (load k i) (domainMeasure n V) :=
    (hb.exp.continuous.aestronglyMeasurable.fun_mul
      (hGrad.inner aestronglyMeasurable_const)).fun_mul
      (hA.inner aestronglyMeasurable_const)
  have hBound (k i : Fin n) : ∀ᵐ x ∂domainMeasure n V,‖load k i x‖ ≤ M*μ := by
    filter_upwards [hCap,ae_restrict_mem hVO.measurableSet] with x hx hxV
    have hNormA : ‖a x‖ ≤ C*μ := hFlux μ ε L hμ hμB hε hL (g x) hx
    have he : Real.exp (b x) ≤ Real.exp J0 :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hb0 x hxV))
    have hSingle (j : Fin n) : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have hFirst : ‖⟪gradient b x,EuclideanSpace.single k 1⟫_ℝ‖ ≤ J1 :=
      (norm_inner_le_norm _ _).trans
        (by rw [hSingle,mul_one];exact hb1 x hxV)
    have hSecond : ‖⟪a x,EuclideanSpace.single i 1⟫_ℝ‖ ≤ C*μ :=
      (norm_inner_le_norm _ _).trans (by rw [hSingle,mul_one];exact hNormA)
    calc
      ‖load k i x‖ =
          Real.exp (b x)*‖⟪gradient b x,EuclideanSpace.single k 1⟫_ℝ‖*
            ‖⟪a x,EuclideanSpace.single i 1⟫_ℝ‖ := by
        dsimp only [load]
        simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp J0*J1*(C*μ) :=
        mul_le_mul (mul_le_mul he hFirst (norm_nonneg _) (Real.exp_pos _).le)
          hSecond (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hJ1)
      _ = M*μ := by dsimp [M];ring
  have hMem k i : MemLp (load k i) 2 (domainMeasure n V) :=
    MemLp.of_bound (hMeas k i) (M*μ) (hBound k i)
  let F := fun k i => (hMem k i).toLp (load k i)
  refine ⟨F,?_,?_⟩
  · intro k i
    filter_upwards [(hMem k i).coeFn_toLp] with x hx
    simpa only [F,load,a,EuclideanSpace.inner_single_right,conj_trivial,one_mul] using hx
  · intro k i
    filter_upwards [(hMem k i).coeFn_toLp,hBound k i] with x hx hbnd
    simpa only [F,hx] using hbnd

end WeightedCalderon.CriticalRegularity
