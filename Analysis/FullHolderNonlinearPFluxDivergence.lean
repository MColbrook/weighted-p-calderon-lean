module
public import FullHolderRadialPowerCalculus
/-! Genuine C1 (indeed C-infinity) nonlinear divergence map in full Holder
jet variables near a noncritical background. Actual power functions are
read by bounded evaluation of the convergent Banach binomial series.
No differentiability or invertibility certificate is an input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]

abbrev HolderDivergenceJetInput (n : ℕ) (a : ℝ) :=
  ((HolderScalar X a) × (Fin n → HolderScalar X a)) ×
    ((Fin n → HolderScalar X a) × (Fin n → Fin n → HolderScalar X a))

def holderPFluxDivergence (n : ℕ) (a p : ℝ)
    (g0 : Fin n → HolderScalar X a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (z : HolderDivergenceJetInput X n a) : HolderScalar X a :=
  (∑ i : Fin n,z.1.2 i*
    holderRadialPower X n a ((p-2)/2) g0 inv0 pow0 z.2.1*z.2.1 i) +
  z.1.1*(holderRadialPower X n a ((p-2)/2) g0 inv0 pow0 z.2.1*
      (∑ i : Fin n,z.2.2 i i) +
    (p-2) • (holderRadialPower X n a ((p-2)/2-1) g0 inv0 pow1 z.2.1*
      (∑ i : Fin n,∑ j : Fin n,z.2.1 i*z.2.1 j*z.2.2 j i)))

theorem holderPFluxDivergence_contDiffAt (n : ℕ) (a p : ℝ)
    (g0 : Fin n → HolderScalar X a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (z : HolderDivergenceJetInput X n a)
    (hz : ‖holderNormalizedSquaredLength X n a g0 inv0 z.2.1‖<1) :
    ContDiffAt ℝ ⊤ (holderPFluxDivergence X n a p g0 inv0 pow0 pow1) z := by
  have hG : ContDiffAt ℝ ⊤ (fun z : HolderDivergenceJetInput X n a => z.2.1) z := by
    fun_prop
  have hB : ContDiffAt ℝ ⊤ (fun z : HolderDivergenceJetInput X n a =>
      holderRadialPower X n a ((p-2)/2) g0 inv0 pow0 z.2.1) z :=
    by
      have hraw := (holderRadialPower_contDiffAt X n a ((p-2)/2)
        g0 inv0 pow0 z.2.1 hz).comp z hG
      exact hraw
  have hC : ContDiffAt ℝ ⊤ (fun z : HolderDivergenceJetInput X n a =>
      holderRadialPower X n a ((p-2)/2-1) g0 inv0 pow1 z.2.1) z :=
    by
      have hraw := (holderRadialPower_contDiffAt X n a ((p-2)/2-1)
        g0 inv0 pow1 z.2.1 hz).comp z hG
      exact hraw
  unfold holderPFluxDivergence
  fun_prop

theorem holderPFluxDivergence_contDiffAt_background (n : ℕ) (a p : ℝ)
    (g0 : Fin n → HolderScalar X a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (gamma : HolderScalar X a) (dgamma : Fin n → HolderScalar X a)
    (H : Fin n → Fin n → HolderScalar X a) :
    ContDiffAt ℝ ⊤ (holderPFluxDivergence X n a p g0 inv0 pow0 pow1)
      ((gamma,dgamma),(g0,H)) := by
  apply holderPFluxDivergence_contDiffAt
  simp

theorem holderPFluxDivergence_value (n : ℕ) (a p : ℝ)
    (g0 : Fin n → HolderScalar X a)
    (inv0 pow0 pow1 : HolderScalar X a)
    (z : HolderDivergenceJetInput X n a)
    (hz : ‖holderNormalizedSquaredLength X n a g0 inv0 z.2.1‖<1)
    (x : X)
    (hPos : 0<∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)
    (hInv : holderScalarValue X inv0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)⁻¹)
    (hPow0 : holderScalarValue X pow0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)^((p-2)/2))
    (hPow1 : holderScalarValue X pow1 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)^((p-2)/2-1)) :
    holderScalarValue X (holderPFluxDivergence X n a p g0 inv0 pow0 pow1 z) x =
      (∑ i : Fin n,holderScalarValue X (z.1.2 i) x*
        (∑ j : Fin n,(holderScalarValue X (z.2.1 j) x)^2)^((p-2)/2)*
          holderScalarValue X (z.2.1 i) x) +
      holderScalarValue X z.1.1 x*
        ((∑ j : Fin n,(holderScalarValue X (z.2.1 j) x)^2)^((p-2)/2)*
          (∑ i : Fin n,holderScalarValue X (z.2.2 i i) x) +
        (p-2)*((∑ j : Fin n,(holderScalarValue X (z.2.1 j) x)^2)^((p-2)/2-1)*
          (∑ i : Fin n,∑ j : Fin n,holderScalarValue X (z.2.1 i) x*
            holderScalarValue X (z.2.1 j) x*holderScalarValue X (z.2.2 j i) x))) := by
  have hB := holderRadialPower_value X n a ((p-2)/2) g0 inv0 pow0 z.2.1 hz
    x hPos hInv hPow0
  have hC := holderRadialPower_value X n a ((p-2)/2-1) g0 inv0 pow1 z.2.1 hz
    x hPos hInv hPow1
  change (holderScalarEvalAlgHom X a x)
    (holderPFluxDivergence X n a p g0 inv0 pow0 pow1 z)=_
  unfold holderPFluxDivergence
  simp only [map_add,map_sum,map_mul,map_smul]
  change (∑ i : Fin n,holderScalarValue X (z.1.2 i) x*
    holderScalarValue X (holderRadialPower X n a ((p-2)/2) g0 inv0 pow0 z.2.1) x*
      holderScalarValue X (z.2.1 i) x) +
    holderScalarValue X z.1.1 x*
      (holderScalarValue X (holderRadialPower X n a ((p-2)/2) g0 inv0 pow0 z.2.1) x*
        (∑ i : Fin n,holderScalarValue X (z.2.2 i i) x) +
      (p-2)*(holderScalarValue X (holderRadialPower X n a ((p-2)/2-1)
        g0 inv0 pow1 z.2.1) x*
        (∑ i : Fin n,∑ j : Fin n,holderScalarValue X (z.2.1 i) x*
          holderScalarValue X (z.2.1 j) x*holderScalarValue X (z.2.2 j i) x)))=_
  rw [hB,hC]

end WeightedCalderon.HolderBanach
end
