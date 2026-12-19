module

public import HalfspaceAffineNormalization
public import HalfspaceNormalUpperDrop
public import HalfspaceNormalUpperGradient

/-! Uniform upper drop after an arbitrary terminal level.
The affine state subtracts a genuine compact H1 function, and its exact
global load correction is retained. On the real ball the correction
vanishes, so the true small-measure normal theorem applies with fixed
normalized levels zero and one half. No normal trace, global constant
state or normalized equation certificate is assumed.
Codex AI; reuses checked native equation calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_affine_small_measure_upper_drop {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ : ℝ) (hα : 0<α) (hΛ : 0≤Λ) :
    ∃ δ : ℝ,0<δ ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)),P∈HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0<R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ k : ℝ),
      0<σ → 0≤k → k<1 →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        wkpBaseCoordinateCLM U x≤1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        k<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        k<wkpBaseCoordinateCLM U x → ‖A i j x‖≤Λ*σ) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        k<wkpBaseCoordinateCLM U x → ‖F j x‖≤((1-k)/R)*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R∩{x | k<wkpBaseCoordinateCLM U x})≤δ →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P (R/2) →
        wkpBaseCoordinateCLM U x≤(1+k)/2 := by
  classical
  obtain ⟨δ,hδ,hDrop⟩ := exists_halfspace_normal_small_measure_upper_drop (m := m)
    hq2 hq α Λ 1 hα hΛ zero_le_one 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
  refine ⟨δ,hδ,?_⟩
  intro P hP R hR A F U σ k hσ hk hk1 hupper hEll hA hF hEq hsmall
  have hd : 0<1-k := sub_pos.mpr hk1
  let t : ℝ := 1/(1-k)
  have ht : 0<t := by dsimp only [t];positivity
  have hprod : t*(1-k)=1 := by dsimp only [t];field_simp
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hCutoff P R (2*R) hR (by linarith)
  let H := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  let V := t • (U-k • H)
  let Fv := nativeAffineEquationLoad A F H k t
  obtain ⟨hb,hl⟩ := halfspace_test_affine_normalization_core (ball P R) isOpen_ball η
    (fun x hx => hone x (ball_subset_closedBall hx)) A F U k t
  change (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
    wkpBaseCoordinateCLM V x=t*(wkpBaseCoordinateCLM U x-k)) at hb
  have hpos (x) (hx : x∈ball P R)
      (hbx : wkpBaseCoordinateCLM V x=t*(wkpBaseCoordinateCLM U x-k))
      (hv : 0<wkpBaseCoordinateCLM V x) : k<wkpBaseCoordinateCLM U x :=
    sub_pos.mp (pos_of_mul_pos_right (hbx ▸ hv) ht.le)
  have hvupper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      wkpBaseCoordinateCLM V x≤1 := by
    filter_upwards [hb,hupper] with x hbx hu hx
    rw [hbx hx]
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right (hu hx) k) ht.le
    exact hh.trans_eq hprod
  have hvEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      0<wkpBaseCoordinateCLM V x → ∀ ξ : Fin (m+1) → ℝ,
        (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i := by
    filter_upwards [hb,hEll] with x hbx he hx hv
    exact he hx (hpos x hx (hbx hx) hv)
  have hvA (i j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      0<wkpBaseCoordinateCLM V x → ‖A i j x‖≤Λ*σ := by
    filter_upwards [hb,hA i j] with x hbx ha hx hv
    exact ha hx (hpos x hx (hbx hx) hv)
  have hvF (j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      0<wkpBaseCoordinateCLM V x → ‖Fv j x‖≤(1/R)*σ := by
    filter_upwards [hb,hl j,hF j] with x hbx hj hf hx hv
    have hbound := hf hx (hpos x hx (hbx hx) hv)
    have hjx : nativeAffineEquationLoad A F H k t j x=t*F j x := hj hx
    rw [hjx,norm_mul,Real.norm_eq_abs,abs_of_pos ht]
    calc t*‖F j x‖ ≤ t*(((1-k)/R)*σ) :=
           mul_le_mul_of_nonneg_left hbound ht.le
         _ = (1/R)*σ := by dsimp only [t];field_simp <;> ring
  have hvEq := native_all_H1_vector_equation_affine A F U H hEq k t
  have hsets : (ball P R∩{x | 0<wkpBaseCoordinateCLM V x})
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (ball P R∩{x | k<wkpBaseCoordinateCLM U x}) := by
    filter_upwards [hb] with x hx
    apply propext
    constructor
    · intro he
      exact ⟨he.1,hpos x he.1 (hx he.1) he.2⟩
    · intro he
      refine ⟨he.1,?_⟩
      change 0<wkpBaseCoordinateCLM V x
      rw [hx he.1]
      exact mul_pos ht (sub_pos.mpr he.2)
  have hvsmall : ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball P R∩{x | 0<wkpBaseCoordinateCLM V x})≤δ := by
    rw [measureReal_congr hsets]
    exact hsmall
  have hvdrop := hDrop P hP R hR A Fv V σ hσ hvupper hvEll hvA hvF hvEq hvsmall
  filter_upwards [hb,hvdrop] with x hbx hv hx
  have hxR : x∈ball P R := ball_subset_ball (by linarith : R/2≤R) hx
  have hh := mul_le_mul_of_nonneg_left (hv hx) hd.le
  rw [hbx hxR] at hh
  have heq : (1-k)*(t*(wkpBaseCoordinateCLM U x-k))=wkpBaseCoordinateCLM U x-k := by
    calc _ = (t*(1-k))*(wkpBaseCoordinateCLM U x-k) := by ring
         _ = _ := by rw [hprod,one_mul]
  rw [heq] at hh
  linarith

end WeightedCalderon.CriticalRegularity
