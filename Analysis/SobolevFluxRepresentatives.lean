module

public import SobolevFluxModel

/-!
# Literal representatives of the Sobolev relative-flux operators

The actual graph products, sums and scalar composition are identified
almost everywhere with their pointwise formulas. No representation or
flux identity is an assumed field.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n k m : ℕ} [NeZero n]

theorem sobolevVectorSquare_ae (hk : (n : ℝ) < 2 * (k : ℝ))
    (U V : Fin m → WholeHk n k) :
    baseRepresentative (sobolevVectorSquare hk U V) =ᵐ[volume]
      (fun x => ∑ i : Fin m, baseRepresentative (U i) x * baseRepresentative (V i) x) := by
  rw [sobolevVectorSquare_apply]
  have hs := baseRepresentative_sum_ae (fun i : Fin m => multiplication hk (U i) (V i))
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hs
  filter_upwards [hs, ae_all_iff.mpr (fun i : Fin m => multiplication_ae hk (U i) (V i))]
    with x hx hi
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hi i)

theorem sobolevVectorCross_ae (q : Fin m → WholeTop n k)
    (U : Fin m → WholeHk n k) :
    baseRepresentative (sobolevVectorCross q U) =ᵐ[volume]
      (fun x => ∑ i : Fin m, baseRepresentative (q i) x * baseRepresentative (U i) x) := by
  rw [sobolevVectorCross_apply]
  have hs := baseRepresentative_sum_ae (fun i : Fin m => wkMultiplication k (q i) (U i))
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hs
  filter_upwards [hs,
    ae_all_iff.mpr (fun i : Fin m => wkMultiplication_base_ae k (q i) (U i))]
    with x hx hi
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hi i)

theorem sobolevSquareIncrement_ae (hk : (n : ℝ) < 2 * (k : ℝ))
    (q : Fin m → WholeTop n k) (g : WholeTop n k) (U : Fin m → WholeHk n k) :
    baseRepresentative (sobolevSquareIncrement hk q g U) =ᵐ[volume]
      (fun x => baseRepresentative g x *
        (2 * (∑ i : Fin m, baseRepresentative (q i) x * baseRepresentative (U i) x) +
          ∑ i : Fin m, baseRepresentative (U i) x * baseRepresentative (U i) x)) := by
  let L := sobolevVectorCross q U
  let S := sobolevVectorSquare hk U U
  have ha := baseRepresentative_add_ae ((2 : ℝ) • L) S
  have hs := baseRepresentative_smul_ae (2 : ℝ) L
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at ha hs
  filter_upwards [wkMultiplication_base_ae k g ((2 : ℝ) • L + S), ha, hs,
    sobolevVectorCross_ae q U, sobolevVectorSquare_ae hk U U]
    with x hg ha hs hL hS
  change baseRepresentative (wkMultiplication k g ((2 : ℝ) • L + S)) x = _
  rw [hg, ha, hs, hL, hS]
  rfl

theorem scalarSobolevReactionRemainder_ae
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (r : ℝ) (U : WholeHk n k) :
    baseRepresentative (reactionRemainder (scalarSobolevReaction hk f hf hf0) r U)
      =ᵐ[volume] (fun x => f (baseRepresentative U x) - r * baseRepresentative U x) := by
  have hsub := baseRepresentative_sub_ae (scalarSobolevReaction hk f hf hf0 U) (r • U)
  have hs := baseRepresentative_smul_ae r U
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hsub hs
  filter_upwards [hsub, hs, scalarSobolevReaction_ae hk f hf hf0 U] with x hsub hs hF
  change baseRepresentative (scalarSobolevReaction hk f hf hf0 U - r • U) x = _
  rw [hsub, hs, hF]
  rfl

theorem sobolevFluxRemainderComponent_ae
    (hk : (n : ℝ) < 2 * (k : ℝ)) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (r : ℝ)
    (q : Fin m → WholeTop n k) (g a : WholeTop n k)
    (U : Fin m → WholeHk n k) (i : Fin m) :
    baseRepresentative (sobolevFluxRemainderComponent hk f hf hf0 r q g a U i)
      =ᵐ[volume] (fun x =>
        let t := baseRepresentative (sobolevSquareIncrement hk q g U) x
        baseRepresentative a x *
          (baseRepresentative (q i) x * (f t - r * t) +
            f t * baseRepresentative (U i) x +
              r * baseRepresentative (q i) x * baseRepresentative g x *
                ∑ j : Fin m, baseRepresentative (U j) x * baseRepresentative (U j) x)) := by
  let T := sobolevSquareIncrement hk q g U
  let S := sobolevVectorSquare hk U U
  let F := scalarSobolevReaction hk f hf hf0 T
  let N := reactionRemainder (scalarSobolevReaction hk f hf hf0) r T
  let C1 := wkMultiplication k (q i) N
  let C2 := multiplication hk F (U i)
  let C3 := r • wkMultiplication k (q i) (wkMultiplication k g S)
  have ha1 := baseRepresentative_add_ae C1 C2
  have ha2 := baseRepresentative_add_ae (C1 + C2) C3
  have hr := baseRepresentative_smul_ae r
    (wkMultiplication k (q i) (wkMultiplication k g S))
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at ha1 ha2 hr
  filter_upwards [wkMultiplication_base_ae k a (C1 + C2 + C3),
    ha1, ha2, hr, wkMultiplication_base_ae k (q i) N,
    multiplication_ae hk F (U i),
    wkMultiplication_base_ae k (q i) (wkMultiplication k g S),
    wkMultiplication_base_ae k g S, sobolevVectorSquare_ae hk U U,
    scalarSobolevReaction_ae hk f hf hf0 T,
    scalarSobolevReactionRemainder_ae hk f hf hf0 r T]
    with x ho ha1 ha2 hr hq hM hqg hg hS hF hN
  change baseRepresentative (wkMultiplication k a (C1 + C2 + C3)) x = _
  rw [ho, ha2, ha1, hr, hq, hM, hqg, hg, hS, hF, hN]
  ring


end

end WeightedCalderon.Nonlinear
