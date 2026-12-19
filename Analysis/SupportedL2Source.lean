module

public import PDE.Spaces.Sobolev.Extension.Lp.ZeroExtension
public import WeakProblem

/-! Actual compact-set L2 sources placed inside the physical domain by
zero extension and restriction. The representative and support property
are proved from the genuine Lp maps. Reuse: PDEAtlas Lp zero extension
(Apache-2.0), Mathlib indicators/integrals. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 def sourceExtension (Ω K : Set (Space n)) (hK : MeasurableSet K) :
    DerivLp n 2 K →L[ℝ] DerivLp n 2 Ω :=
  (restrictDerivLp (subset_univ Ω)).comp (SobolevSpace.Extension.Lp.zeroExtendLp hK)

 theorem sourceExtension_ae (Ω K : Set (Space n)) (hK : MeasurableSet K)
    (F : DerivLp n 2 K) :
    (sourceExtension Ω K hK F : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Ω]
      K.indicator (F : Space n → ℝ) :=
  (restrictDerivLp_apply_ae (subset_univ Ω) (SobolevSpace.Extension.Lp.zeroExtendLp hK F)).trans
    (ae_mono (domainMeasure_le (subset_univ Ω))
      (SobolevSpace.Extension.Lp.zeroExtendLp_apply_ae hK F))

 theorem sourceExtension_zero_outside (Ω K : Set (Space n)) (hK : MeasurableSet K)
    (F : DerivLp n 2 K) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, x ∉ K → sourceExtension Ω K hK F x = 0 := by
  filter_upwards [sourceExtension_ae Ω K hK F] with x hx hxK
  rw [hx,indicator_of_notMem hxK]

 theorem sourceExtension_pairing (Ω K : Set (Space n)) (hK : MeasurableSet K)
    (hKΩ : K ⊆ Ω) (F : DerivLp n 2 K) (φ : Space n → ℝ) :
    (∫ x, sourceExtension Ω K hK F x * φ x ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, F x * φ x ∂SobolevSpace.domainMeasure n K := by
  classical
  calc
    _ = ∫ x, K.indicator (fun x => F x * φ x) x ∂SobolevSpace.domainMeasure n Ω := by
      apply integral_congr_ae
      filter_upwards [sourceExtension_ae Ω K hK F] with x hx
      rw [hx]
      by_cases hxK : x ∈ K <;> simp [Set.indicator,hxK]
    _ = ∫ x in K, F x * φ x ∂SobolevSpace.domainMeasure n Ω := integral_indicator hK
    _ = _ := by
      rw [SobolevSpace.domainMeasure,Measure.restrict_restrict hK,inter_eq_left.mpr hKΩ]

end WeightedCalderon.GreenSource

end
