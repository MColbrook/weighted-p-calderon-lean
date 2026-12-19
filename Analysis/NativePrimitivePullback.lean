module

public import NativePrimitiveRowAE
public import NativeNegativeBallPullback

/-!
# Actual affine covariance of bounded H1 flux primitives

The true weak derivative chain rule contributes the same spatial factor
a to the state and primitive derivatives. The drift is the genuine
infinity class a*beta(z+a*y), while the primitive itself has no extra
factor. Actual a.e. formulas prove the literal native L2 row identity.
Genuine H1 pullbacks and infinity CLMs construct all transported objects;
the actual primitive cap is preserved and drift norm is at most a||beta||.
Reuse: pinned PDEAtlas actual weak H1 affine pullback and Lp CLMs.
New primitive covariance proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem native_scaledBall_primitive_row {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (H : Fin n → WkpSpaceOn n 1 2 (ball z (a*r)))
    (β : DerivLp n ∞ (ball z (a*r))) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (A' : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (H' : Fin n → WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (β' : DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hA' : ∀ i j,(A' i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y))
    (hv : ∀ j,(wkpCoordinateCLM (singleDerivIndex n j) v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => a*wkpCoordinateCLM (singleDerivIndex n j) u (ballHomeomorph z ha y))
    (hHb : ∀ i,(wkpBaseCoordinateCLM (H' i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => wkpBaseCoordinateCLM (H i) (ballHomeomorph z ha y))
    (hHd : ∀ i j,(wkpCoordinateCLM (singleDerivIndex n j) (H' i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => a*wkpCoordinateCLM (singleDerivIndex n j) (H i) (ballHomeomorph z ha y))
    (hβ' : (β' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => a*β (ballHomeomorph z ha y)) :
    ∀ i,(∑ j : Fin n,A' i j • wkpCoordinateCLM (singleDerivIndex n j) v)=
      wkpCoordinateCLM (singleDerivIndex n k) (H' i)-β' • wkpBaseCoordinateCLM (H' i) := by
  apply native_primitive_row_of_ae
  intro i
  have hcomp := (ae_comp_ballHomeomorph_iff z ha r _).mpr (native_primitive_row_ae A u H β k hRow i)
  filter_upwards [hcomp,ae_all_iff.mpr (hA' i),ae_all_iff.mpr hv,hHb i,hHd i k,hβ']
    with y hrow hArep hvrep hHbase hHder hβrep
  simp only [hArep,hvrep,hHbase,hHder,hβrep]
  calc
    (∑ j : Fin n,A i j (ballHomeomorph z ha y)*(a*wkpCoordinateCLM (singleDerivIndex n j) u (ballHomeomorph z ha y)))=
        a*(∑ j : Fin n,A i j (ballHomeomorph z ha y)*wkpCoordinateCLM (singleDerivIndex n j) u (ballHomeomorph z ha y)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [hrow]; ring

theorem exists_actual_scaledBall_primitive_pullback {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (A : Fin n → Fin n → DerivLp n ∞ (ball z (a*r)))
    (u : WkpSpaceOn n 1 2 (ball z (a*r)))
    (H : Fin n → WkpSpaceOn n 1 2 (ball z (a*r)))
    (β : DerivLp n ∞ (ball z (a*r))) (k : Fin n)
    (hRow : ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
      wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))
    (C : ℝ) (hCap : ∀ i,∀ᵐ x ∂domainMeasure n (ball z (a*r)),‖wkpBaseCoordinateCLM (H i) x‖ ≤ C)
    (A' : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (v : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hA' : ∀ i j,(A' i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => A i j (ballHomeomorph z ha y))
    (hv : ∀ j,(wkpCoordinateCLM (singleDerivIndex n j) v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball 0 r)] fun y => a*wkpCoordinateCLM (singleDerivIndex n j) u (ballHomeomorph z ha y)) :
    ∃ (H' : Fin n → WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) r))
      (β' : DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r)),
      ‖β'‖ ≤ a*‖β‖ ∧
      (∀ i,∀ᵐ y ∂domainMeasure n (ball 0 r),‖wkpBaseCoordinateCLM (H' i) y‖ ≤ C) ∧
      ∀ i,(∑ j : Fin n,A' i j • wkpCoordinateCLM (singleDerivIndex n j) v)=
        wkpCoordinateCLM (singleDerivIndex n k) (H' i)-β' • wkpBaseCoordinateCLM (H' i) := by
  choose H' hHb hHd using (fun i => exists_scaledBallSobolevPullback z ha r (H i))
  let β0 := nativeBallTopPullback z ha r β
  let β' : DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) r) := a • β0
  have hβrep : (β' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball 0 r)]
      fun y => a*β (ballHomeomorph z ha y) := by
    filter_upwards [Lp.coeFn_smul a β0,nativeBallTopPullback_ae z ha r β] with y hs hp
    exact hs.trans (congrArg (a * ·) hp)
  refine ⟨H',β',?_,?_,native_scaledBall_primitive_row z ha r A u H β k hRow A' v H' β' hA' hv hHb hHd hβrep⟩
  · change ‖a • β0‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (nativeBallTopPullback_norm_le z ha r β) ha.le
  · intro i
    filter_upwards [hHb i,(ae_comp_ballHomeomorph_iff z ha r _).mpr (hCap i)] with y hy hcy
    exact (congrArg norm hy).trans_le hcy


end WeightedCalderon.CriticalRegularity
