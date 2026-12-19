module

public import SingularRoughSourceRecovery
public import LocalIntegralTestSeparation
public import PositiveKernelSourceIntegrability
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Actual weighted-form/kernel pairing for arbitrary compact singular L2
sources, including overlapping supports. The recovered actual global H1_0
source states retain their genuine critical constraint and finite energy;
their proved all-form source equation supplies the literal DJ pairing.
Real L2 value symmetry gives actual kernel reciprocity. No rough-source
point value, desired form identity or pole-L2 bound is assumed.
Author: Codex AI; actual constrained source and attributed
L2 integration/Hilbert foundations reused. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical


local notation "globalGreen" => Kern
local notation "Ropen" => (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "smooth" => actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR


local notation "potential" => actualSingularKernelSourcePotential D hp hp2 γ a hγ haCont R hR hRreg haR

local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont
local notation "rsource" => regularTestSource D.carrier Ropen D.bounded (hRreg.trans inter_subset_left)
local notation "hRΩ" => hRreg.trans inter_subset_left

 theorem actualSingularKernelSourcePotential_weighted_pairing
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKR : K ⊆ R) (hLR : L ⊆ R)
    (F G : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (hGL : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ L → G y = 0) :
    Integrable (fun x => F x * potential G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => potential F x * G x) (domainMeasure D.carrier) ∧
    Integrable (fun x => ⟪wkpGradientCLM (S0 F) x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ) (domainMeasure D.carrier) ∧
    (∫ x, ⟪wkpGradientCLM (S0 F) x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ ∂domainMeasure D.carrier) =
      (∫ x, F x * potential G x ∂domainMeasure D.carrier) ∧
    (∫ x, F x * potential G x ∂domainMeasure D.carrier) =
      ∫ x, potential F x * G x ∂domainMeasure D.carrier := by
  have hμ : (domainMeasure D.carrier).restrict R =
      SobolevSpace.domainMeasure (m+1) R := by
    simp only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hR.measurableSet,
      inter_eq_left.mpr hRΩ]
  have hrF : potential F =ᵐ[(domainMeasure D.carrier).restrict R]
      (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ) := by
    rw [hμ]
    exact actualSingularKernelSourcePotential_ae_true_inverse
      D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR F hFK
  have hrG : potential G =ᵐ[(domainMeasure D.carrier).restrict R]
      (wkpBaseCoordinateCLM (S0 G) : Space (m+1) → ℝ) := by
    rw [hμ]
    exact actualSingularKernelSourcePotential_ae_true_inverse
      D hp hp2 γ a hγ haCont R hR hRreg haR L hL hLR G hGL
  have hcF := (ae_restrict_iff' hR.measurableSet).mp hrF
  have hcG := (ae_restrict_iff' hR.measurableSet).mp hrG
  have hEqF : (fun x => F x * wkpBaseCoordinateCLM (S0 G) x)
      =ᵐ[domainMeasure D.carrier] fun x => F x * potential G x := by
    filter_upwards [hFK,hcG] with x hx hread
    by_cases hxK : x ∈ K
    · rw [hread (hKR hxK)]
    · rw [hx hxK,zero_mul,zero_mul]
  have hEqG : (fun x => wkpBaseCoordinateCLM (S0 F) x * G x)
      =ᵐ[domainMeasure D.carrier] fun x => potential F x * G x := by
    filter_upwards [hGL,hcF] with x hx hread
    by_cases hxL : x ∈ L
    · rw [hread (hLR hxL)]
    · rw [hx hxL,mul_zero,mul_zero]
  have hFI : Integrable (fun x => F x * wkpBaseCoordinateCLM (S0 G) x)
      (domainMeasure D.carrier) :=
    (L2.integrable_inner (𝕜 := ℝ) F (wkpBaseCoordinateCLM (S0 G))).congr
      (Eventually.of_forall fun x => by
        simp only [RCLike.inner_apply,conj_trivial]
        ring)
  have hGI : Integrable (fun x => wkpBaseCoordinateCLM (S0 F) x * G x)
      (domainMeasure D.carrier) :=
    (L2.integrable_inner (𝕜 := ℝ) (wkpBaseCoordinateCLM (S0 F)) G).congr
      (Eventually.of_forall fun x => by
        simp only [RCLike.inner_apply,conj_trivial]
        ring)
  have hSF := actualSingularSource_isSolution D hp hp2 γ a hγ haCont F
  have hSG := actualSingularSource_isSolution D hp hp2 γ a hγ haCont G
  have hQ : Integrable (fun x => ⟪wkpGradientCLM (S0 F) x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ) (domainMeasure D.carrier) ∧
      (∫ x, ⟪wkpGradientCLM (S0 F) x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 G) x)⟫_ℝ ∂domainMeasure D.carrier) =
        ∫ x, F x * wkpBaseCoordinateCLM (S0 G) x ∂domainMeasure D.carrier :=
    hSF.2.2 (actualSingularSource D hp hp2 γ a hγ haCont G) hSG.1 hSG.2.1
  have hs := actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont F G
  have hsym : (∫ x, F x * wkpBaseCoordinateCLM (S0 G) x ∂domainMeasure D.carrier) =
      ∫ x, wkpBaseCoordinateCLM (S0 F) x * G x ∂domainMeasure D.carrier := by
    calc
      _ = ⟪F,wkpBaseCoordinateCLM (S0 G)⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards with x
        simp only [RCLike.inner_apply,conj_trivial]
        ring
      _ = ⟪wkpBaseCoordinateCLM (S0 F),G⟫_ℝ := hs.symm
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards with x
        simp only [RCLike.inner_apply,conj_trivial]
        ring
  exact ⟨hFI.congr hEqF,hGI.congr hEqG,hQ.1,hQ.2.trans (integral_congr_ae hEqF),
    (integral_congr_ae hEqF).symm.trans (hsym.trans (integral_congr_ae hEqG))⟩

end WeightedCalderon.SingularSource
end
