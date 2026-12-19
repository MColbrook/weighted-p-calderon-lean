module
public import ActualEquivalentOperatorNorm
public import ActualCommonSobolevScaledOperator
/-! Genuine Banach realization of the exact local full Hh Hilbert norm.
Every native weak derivative is weighted by h^order, with h>0.
A finite inverse row bound proves injectivity and completeness; no
Banach or scaled-norm certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualScaledJetCLM {n m : ℕ} (Ω : Set (ℝ^n)) (h : ℝ) :
    WkpSpaceOn n m 2 Ω →L[ℝ] WkpAmbientOn n m 2 Ω := by
  classical
  let e := PiLp.continuousLinearEquiv (𝕜:=ℝ) (p:=2)
    (β:=fun _ : DerivIndex n m => DerivLp n 2 Ω)
  exact e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun alpha : DerivIndex n m =>
      (h^alpha.toList.length) • wkpCoordinateCLM alpha)

theorem actual_scaled_jet_coordinate {n m : ℕ} (Ω : Set (ℝ^n)) (h : ℝ)
    (U : WkpSpaceOn n m 2 Ω) (alpha : DerivIndex n m) :
    actualScaledJetCLM Ω h U alpha=
      (h^alpha.toList.length) • wkpCoordinateCLM alpha U := rfl

theorem actual_scaled_jet_norm {n m : ℕ} (Ω : Set (ℝ^n))
    {h : ℝ} (hh : 0 ≤ h) (U : WkpSpaceOn n m 2 Ω) :
    ‖actualScaledJetCLM Ω h U‖=localScaledHilbertNorm h U := by
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ alpha : DerivIndex n m,‖actualScaledJetCLM Ω h U alpha‖^2)=_
  unfold localScaledHilbertNorm
  congr 1
  apply Finset.sum_congr rfl
  intro alpha _
  rw [actual_scaled_jet_coordinate,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hh _)]

theorem actual_scaled_jet_native_inverse_bound {n m : ℕ}
    (Ω : Set (ℝ^n)) {h : ℝ} (hh : 0<h) (U : WkpSpaceOn n m 2 Ω) :
    ‖U‖ ≤ (∑ alpha : DerivIndex n m,(h^alpha.toList.length)⁻¹)*
      ‖actualScaledJetCLM Ω h U‖ := by
  classical
  calc
    ‖U‖ ≤ ∑ alpha : DerivIndex n m,‖wkpCoordinateCLM alpha U‖ :=
      actual_native_norm_le_coordinate_sum U
    _ ≤ ∑ alpha : DerivIndex n m,
        (h^alpha.toList.length)⁻¹*‖actualScaledJetCLM Ω h U‖ := by
      apply Finset.sum_le_sum
      intro alpha _
      have hp : 0<h^alpha.toList.length := pow_pos hh _
      have hb := PiLp.norm_apply_le (actualScaledJetCLM Ω h U) alpha
      rw [actual_scaled_jet_coordinate,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hb
      calc
        ‖wkpCoordinateCLM alpha U‖=
          (h^alpha.toList.length)⁻¹*((h^alpha.toList.length)*‖wkpCoordinateCLM alpha U‖) := by
            rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)
    _ = _ := by rw [Finset.sum_mul]

theorem actual_scaled_jet_injective {n m : ℕ}
    (Ω : Set (ℝ^n)) {h : ℝ} (hh : 0<h) :
    Function.Injective (actualScaledJetCLM (m:=m) Ω h) := by
  intro U V hUV
  have hz := actual_scaled_jet_native_inverse_bound Ω hh (U-V)
  rw [map_sub,hUV,sub_self,norm_zero,mul_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

instance actualScaledJetInjectiveFact {n m : ℕ}
    (Ω : Set (ℝ^n)) (h : ℝ) [Fact (0<h)] :
    Fact (Function.Injective (actualScaledJetCLM (m:=m) Ω h)) :=
  ⟨actual_scaled_jet_injective Ω Fact.out⟩

abbrev ActualLocalScaledSobolev {n m : ℕ} (Ω : Set (ℝ^n)) (h : ℝ) :=
  WeightedCalderon.ActualOperatorNormModel (actualScaledJetCLM (m:=m) Ω h)

def actualLocalScaledSobolevEquiv {n m : ℕ}
    (Ω : Set (ℝ^n)) (h : ℝ) [Fact (0<h)] :
    WkpSpaceOn n m 2 Ω ≃L[ℝ] ActualLocalScaledSobolev (m:=m) Ω h :=
  WeightedCalderon.actualOperatorNormModelEquiv (actualScaledJetCLM Ω h)
    (∑ alpha : DerivIndex n m,(h^alpha.toList.length)⁻¹)
    (actual_scaled_jet_native_inverse_bound Ω Fact.out)

instance actualLocalScaledSobolevComplete {n m : ℕ}
    (Ω : Set (ℝ^n)) (h : ℝ) [Fact (0<h)] :
    CompleteSpace (ActualLocalScaledSobolev (m:=m) Ω h) :=
  WeightedCalderon.actual_operator_norm_model_complete (actualScaledJetCLM Ω h)
    (∑ alpha : DerivIndex n m,(h^alpha.toList.length)⁻¹)
    (actual_scaled_jet_native_inverse_bound Ω Fact.out)

theorem actual_local_scaled_sobolev_norm {n m : ℕ}
    (Ω : Set (ℝ^n)) (h : ℝ) [Fact (0<h)]
    (U : ActualLocalScaledSobolev (m:=m) Ω h) :
    ‖U‖=localScaledHilbertNorm h (show WkpSpaceOn n m 2 Ω from U) := by
  rw [WeightedCalderon.actual_operator_norm_model_norm]
  exact actual_scaled_jet_norm Ω (Fact.out : 0<h).le U

end WeightedCalderon.Friedrichs
end
