module

public import HalfspaceCompactStripGradient
public import HalfspaceSupportedH1Sobolev
public import BallNormFactors

/-! Genuine no-trace, radius-correct Sobolev estimate for a compact normal strip.
Actual clamp values/weak rows give the derivative-cutoff moment. Genuine H1
even reflection gives supported Sobolev with no reflected PDE and no zero
trace premise. The actual cutoff-gradient estimate is derived, not supplied.
No whole ambient finite measure or boundary continuity is inferred.
Codex AI; attributed genuine native reflection/Sobolev.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_compact_lower_strip_sobolev {m : ℕ}
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ Cs : ℝ,0 < Cs ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (lo k : ℝ),lo ≤ k →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      tsupport η.toFun ⊆ ball P R →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
        wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → ∀ i,
        wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
          if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
            -wkpCoordinateCLM (singleDerivIndex (m+1) i) N x else 0) →
      ∀ K : ℝ,0 ≤ K → (∀ i x,|PDE.partialDeriv i η.toFun x| ≤ K) →
      let qη : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η;
      MemLp (wkpBaseCoordinateCLM (cutoffCLM η T)) q
        (domainMeasure (m+1) (HalfSpace.upper (m+1))) ∧
      (normFactor (m+1) (2*R) q)^2*
        (eLpNorm (wkpBaseCoordinateCLM (cutoffCLM η T)) q
          (domainMeasure (m+1) (HalfSpace.upper (m+1)))).toReal^2 ≤
        Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2*
          (2*(∑ i,‖qη • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)+
            2*((m+1 : ℕ) : ℝ)*K^2*(k-lo)^2*
              (domainMeasure (m+1) (HalfSpace.upper (m+1))).real (nativeCompactLowerSet N k η)) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨Cs,hCs,hSob⟩ := exists_halfspace_supported_H1_scaled_sobolev (n := m+1) hq2 hq
  refine ⟨Cs,hCs,?_⟩
  intro P hP R hR N T lo k hlok η hηball hT hDT K hK hDη qη
  have hz : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ ball P R → wkpBaseCoordinateCLM (cutoffCLM η T) x=0 := by
    filter_upwards [cutoffCLM_base_apply_ae η T] with x hx hxb
    have he : η.toFun x=0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxb (hηball hs))
    change wkpBaseCoordinateCLM (cutoffCLM η T) x=η.toFun x*wkpBaseCoordinateCLM T x at hx
    rw [hx,he,zero_mul]
  obtain ⟨hm,hs⟩ := hSob P hP R hR (cutoffCLM η T) hz
  have hsq := pow_le_pow_left₀
    (mul_nonneg (normFactor_pos (n := m+1) (by positivity : 0 < 2*R) q).le ENNReal.toReal_nonneg) hs 2
  have hg := native_compact_lower_strip_cutoff_gradient N T lo k hlok η hT hDT K hK hDη
  have hScaled := mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2)
  refine ⟨hm,?_⟩
  calc
    _ ≤ Cs^2*(normFactor (m+1) (2*R) 2)^2*(2*R)^2*
        ‖wkpGradientCLM (cutoffCLM η T)‖^2 := by
      convert! hsq using 1 <;> ring
    _ ≤ _ := hScaled

end WeightedCalderon.CriticalRegularity
