module

public import SingularRoughSourcePotential
public import LocalIntegralTestSeparation
public import PositiveKernelSourceIntegrability
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Actual recovery of arbitrary compact L2 source solutions by the true
constrained singular Green kernel. Genuine Fubini, actual inverse L2 value
symmetry and the compact-test fundamental lemma identify the kernel
potential with the actual global H1 constrained source readout on the whole
regular region, including source support, almost everywhere. The literal
weak DJ equation is retained. No pole-L2 row or desired representation.
Author: Codex AI; actual constrained inverse/compact
forcing foundations and attributed integration/Sobolev proofs reused. -/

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

 theorem actualSingularKernelSourcePotential_test_inverse_pairing
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (φ : SmoothTest Ropen) :
    Integrable (fun x => φ x * potential F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => φ x * wkpBaseCoordinateCLM (S0 F) x) (domainMeasure D.carrier) ∧
    (∫ x, φ x * potential F x ∂domainMeasure D.carrier) =
      ∫ x, φ x * wkpBaseCoordinateCLM (S0 F) x ∂domainMeasure D.carrier := by
  have ht := actualSingularKernelSourcePotential_test_pairing
    D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR F hFK φ
  have hμ : (domainMeasure D.carrier).restrict R =
      SobolevSpace.domainMeasure (m+1) R := by
    simp only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hR.measurableSet,
      inter_eq_left.mpr hRΩ]
  have hr := actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR φ
  have hr' : reading φ =ᵐ[(domainMeasure D.carrier).restrict R]
      (wkpBaseCoordinateCLM (S0 (rsource φ)) : Space (m+1) → ℝ) := by
    rwa [hμ]
  have hcond : ∀ᵐ x ∂domainMeasure D.carrier,
      x ∈ R → reading φ x = wkpBaseCoordinateCLM (S0 (rsource φ)) x :=
    (ae_restrict_iff' hR.measurableSet).mp hr' 
  have hEq : (fun x => F x * reading φ x) =ᵐ[domainMeasure D.carrier]
      fun x => F x * wkpBaseCoordinateCLM (S0 (rsource φ)) x := by
    filter_upwards [hFK,hcond] with x hx hread
    by_cases hxK : x ∈ K
    · rw [hread (hKR hxK)]
    · rw [hx hxK,zero_mul,zero_mul]
  have hI : Integrable
      (fun x => φ x * wkpBaseCoordinateCLM (S0 F) x) (domainMeasure D.carrier) :=
    (L2.integrable_inner (𝕜 := ℝ) (wkpBaseCoordinateCLM (S0 F)) (rsource φ)).congr (by
      filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx])
  have hiF : ⟪F,wkpBaseCoordinateCLM (S0 (rsource φ))⟫_ℝ =
      ∫ x, F x * wkpBaseCoordinateCLM (S0 (rsource φ)) x ∂domainMeasure D.carrier := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp only [RCLike.inner_apply,conj_trivial]
    ring
  have hiS : ⟪wkpBaseCoordinateCLM (S0 F),rsource φ⟫_ℝ =
      ∫ x, φ x * wkpBaseCoordinateCLM (S0 F) x ∂domainMeasure D.carrier := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [regularTestSource_ae D.carrier Ropen D.bounded hRΩ φ] with x hx
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hx]
  have hs : ⟪wkpBaseCoordinateCLM (S0 F),rsource φ⟫_ℝ =
      ⟪F,wkpBaseCoordinateCLM (S0 (rsource φ))⟫_ℝ :=
    actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont F (rsource φ)
  refine ⟨ht.1,hI,?_⟩
  exact ht.2.2.trans ((integral_congr_ae hEq).trans (hiF.symm.trans (hs.symm.trans hiS)))

 theorem actualSingularKernelSourcePotential_ae_true_inverse
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    potential F =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) :=
    ⟨by
      change (volume : Measure (Space (m+1))).restrict (D.carrier : Set (Space (m+1))) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  have hμ : (domainMeasure D.carrier).restrict R =
      SobolevSpace.domainMeasure (m+1) R := by
    simp only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hR.measurableSet,
      inter_eq_left.mpr hRΩ]
  let v : Space (m+1) → ℝ := (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ)
  have hvΩ : Integrable v (domainMeasure D.carrier) :=
    (Lp.memLp (wkpBaseCoordinateCLM (S0 F))).integrable (by norm_num)
  have hv : IntegrableOn v R (volume : Measure (Space (m+1))) := by
    have hh : Integrable v ((domainMeasure D.carrier).restrict R) := hvΩ.restrict
    simpa only [hμ,SobolevSpace.domainMeasure,IntegrableOn] using hh
  have hpot := actualSingularKernelSourcePotential_locallyIntegrable
    D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR F hFK
  have hAE := locallyIntegrable_ae_eq_of_compact_test_pairings D.carrier R hR hRΩ
    (potential F) v hpot hv.locallyIntegrableOn (by
      intro φ
      have ht := actualSingularKernelSourcePotential_test_inverse_pairing
        D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR F hFK φ
      calc
        (∫ x, potential F x * φ x ∂domainMeasure D.carrier) =
            ∫ x, φ x * potential F x ∂domainMeasure D.carrier :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        _ = ∫ x, φ x * v x ∂domainMeasure D.carrier := ht.2.2
        _ = ∫ x, v x * φ x ∂domainMeasure D.carrier :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
  simpa only [SobolevSpace.domainMeasure] using hAE

 theorem actualSingularKernelSourcePotential_tested
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    potential F =ᵐ[SobolevSpace.domainMeasure (m+1) R]
      (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ) ∧
    ∀ φ : SmoothTest D.carrier, tsupport (φ : Space (m+1) → ℝ) ⊆ R →
      Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
        (wkpGradientCLM (S0 F) x),gradient (φ : Space (m+1) → ℝ) x⟫_ℝ)
        (domainMeasure D.carrier) ∧
      Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (S0 F) x),
          gradient (φ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
        ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  refine ⟨actualSingularKernelSourcePotential_ae_true_inverse
    D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR F hFK,?_⟩
  intro φ hφ
  exact actualSingularSource_smoothTest D hp hp2 γ a hγ haCont F φ
    (fun x hx ↦ (hRreg (hφ hx)).2)

end WeightedCalderon.SingularSource
end
