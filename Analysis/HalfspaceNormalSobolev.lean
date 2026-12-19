module

public import HalfspaceNormalTailMoment
public import BallNormFactors

/-! Actual radius-normalized Sobolev/measure gain for the normal H1 law.
The genuine nonsymmetric one-test equation, attained-window bounds and
the SAME constitutive scale give a scale-free gradient budget. The true
no-trace halfspace Sobolev theorem and actual local tail moment produce
the displayed radius-correct gain. No normal trace, H10 unknown, reflected
PDE, desired Sobolev bound or unknown continuity is supplied. The constant
precedes all radii, constitutive scales and states, including dimension 2.
Source active-band instantiation and infinite oscillation remain separate.
Reuse attributed actual native energy/reflection/scaling and finite L2
tail calculus. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_relative_sobolev_measure_bound {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ Cs : ℝ,0 < Cs ∧ ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E),
      domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞ → E ⊆ ball P R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (k H α Λ σ M : ℝ) (hk : 0 ≤ k),k ≤ H → 0 < α → 0 ≤ Λ → 0 < σ → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E → wkpBaseCoordinateCLM U x ≤ H) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ*σ) →
      ∀ (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      (∀ x,0 ≤ η x ∧ η x ≤ 1) → tsupport η.toFun ⊆ E →
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
        (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))) =
        -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))⟫_ℝ) →
      ∀ B : ℝ,0 ≤ B → (∀ x,‖fderiv ℝ η.toFun x‖ ≤ B) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M*σ) →
      let T := halfspaceUpperTailState k hk U
      MemLp (wkpBaseCoordinateCLM (cutoffCLM η T)) q (domainMeasure (m+1) (HalfSpace.upper (m+1))) ∧
      α^2*(normFactor (m+1) (2*R) q)^2*
        (eLpNorm (wkpBaseCoordinateCLM (cutoffCLM η T)) q (domainMeasure (m+1) (HalfSpace.upper (m+1)))).toReal^2≤
      Cs^2*(2*R)^2*
        (((16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*B^2*(H-k)^2+8*(m+1)*M^2))*
          (((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
            (E ∩ {x | k < wkpBaseCoordinateCLM U x})) := by
  obtain ⟨Cs,hCs,hSob⟩ := exists_halfspace_supported_H1_scaled_sobolev (n := m+1) hq2 hq
  refine ⟨Cs,hCs,?_⟩
  intro P hP R hR E hE hμE hEball A F U k H α Λ σ M hk hkH hα hΛ hσ hM
    hupper hEll hAnorm η hη hηE hEq B hB hD hF
  let T := halfspaceUpperTailState k hk U
  let e := (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (E ∩ {x | k < wkpBaseCoordinateCLM U x})
  let I := ∫ x in E,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure (m+1) (HalfSpace.upper (m+1))
  let Z : ℝ := (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*B^2
  have hZ : 0 ≤ Z := by dsimp only [Z];positivity
  have hz : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∉ball P R → wkpBaseCoordinateCLM (cutoffCLM η T) x=0 := by
    filter_upwards [cutoffCLM_base_apply_ae η T] with x hx hxb
    have he : η.toFun x=0 := image_eq_zero_of_notMem_tsupport (fun hs => hxb (hEball (hηE hs)))
    change wkpBaseCoordinateCLM (cutoffCLM η T) x=η.toFun x*wkpBaseCoordinateCLM T x at hx
    rw [hx,he,zero_mul]
  obtain ⟨hm,hs⟩ := hSob P hP R hR (cutoffCLM η T) hz
  have hg := halfspace_window_relative_H1_normal_caccioppoli E hE hμE A F U k hk α Λ σ M 0
    hα hΛ hσ hM (by norm_num) hEll hAnorm η hη hηE hEq B hB hD (by simpa only [zero_add,mul_one] using hF)
  have hmoment := halfspace_H1_upper_tail_local_moment U E hE hμE H k hk hkH hupper
  have hgrad : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2≤
      (Z*(H-k)^2+8*(m+1)*M^2)*e := by
    have hzi := mul_le_mul_of_nonneg_left hmoment hZ
    change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2≤Z*I+8*(m+1)*M^2*(0+1)^2*e at hg
    change Z*I≤Z*((H-k)^2*e) at hzi
    nlinarith only [hg,hzi]
  have hs2 := pow_le_pow_left₀
    (mul_nonneg (normFactor_pos (n := m+1) (by positivity : 0 < 2*R) q).le ENNReal.toReal_nonneg) hs 2
  have hsα := mul_le_mul_of_nonneg_left hs2 (sq_nonneg α)
  have he := mul_le_mul_of_nonneg_left hgrad
    (by positivity : 0 ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2)
  refine ⟨hm,?_⟩
  calc
    _ ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2*
        (α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2) := by
      convert! hsα using 1 <;> ring
    _ ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2*
        ((Z*(H-k)^2+8*(m+1)*M^2)*e) := he
    _ = _ := by
      rw [ball_normFactor_sq_two (m+1) (by positivity : 0 < 2*R)]
      dsimp only [Z,e]
      ring

end WeightedCalderon.CriticalRegularity
