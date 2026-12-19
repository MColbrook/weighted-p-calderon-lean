module

public import NativePositiveMatrixEnergy

/-! Actual add/subtract/zero linearity in the L-infinity multiplier.
The genuine Lp multiplication representative proves these identities;
no unavailable module structure over the coefficient Lp ring is presumed.
This is the coefficient-side linearity needed for a real nonsymmetric
matrix correction. Reuse PDEAtlas Apache-2.0 mulLpLeft actual AE action
and Mathlib true Lp class extensionality/ring algebra.
New assembly Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem native_Linfty_mul_add_left {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (a b : DerivLp n ∞ Ω) (X : DerivLp n 2 Ω) :
    mulLpLeft (a+b) X=mulLpLeft a X+mulLpLeft b X := by
  apply Lp.ext
  filter_upwards [mulLpLeft_apply_ae (a+b) X,mulLpLeft_apply_ae a X,mulLpLeft_apply_ae b X,
    Lp.coeFn_add a b,Lp.coeFn_add (mulLpLeft a X) (mulLpLeft b X)] with x hl ha hb hc hr
  change (a+b) x=a x+b x at hc
  change (mulLpLeft a X+mulLpLeft b X) x=(mulLpLeft a X) x+(mulLpLeft b X) x at hr
  rw [hl,hr,hc,ha,hb]
  ring

theorem native_Linfty_mul_sub_left {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (a b : DerivLp n ∞ Ω) (X : DerivLp n 2 Ω) :
    mulLpLeft (a-b) X=mulLpLeft a X-mulLpLeft b X := by
  apply Lp.ext
  filter_upwards [mulLpLeft_apply_ae (a-b) X,mulLpLeft_apply_ae a X,mulLpLeft_apply_ae b X,
    Lp.coeFn_sub a b,Lp.coeFn_sub (mulLpLeft a X) (mulLpLeft b X)] with x hl ha hb hc hr
  change (a-b) x=a x-b x at hc
  change (mulLpLeft a X-mulLpLeft b X) x=(mulLpLeft a X) x-(mulLpLeft b X) x at hr
  rw [hl,hr,hc,ha,hb]
  ring

theorem native_Linfty_mul_zero_left {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (X : DerivLp n 2 Ω) : mulLpLeft (0 : DerivLp n ∞ Ω) X=0 := by
  apply Lp.ext
  filter_upwards [mulLpLeft_apply_ae (0 : DerivLp n ∞ Ω) X,
    Lp.coeFn_zero ℝ ∞ (domainMeasure n Ω),Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)]
      with x hx hTop hTwo
  simp only [Pi.zero_apply] at hTop hTwo
  rw [hx,hTop,hTwo,zero_mul]

end WeightedCalderon.CriticalRegularity
