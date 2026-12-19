module

public import SingularRoughSourceIntegrability
public import PositiveKernelSourceIntegrability
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Actual constrained singular Green convolution for arbitrary compact L2
sources. True joint integrability gives Fubini compact-test pairings, genuine
local L1, and actual row integrability AE on every compact regular window.
No integral at every rough-data pole, pole-row L2 estimate or desired
representation certificate. Dimension two and the full 1<p<2 range retained.
Author: Codex AI; adapts own proved superquadratic
potential/integrability argument using the actual singular inverse/readings
and attributed pinned integration/compact-cutoff APIs. -/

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

local notation "hRΩ" => hRreg.trans inter_subset_left

 def actualSingularKernelSourcePotential
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) (x : Space (m+1)) : ℝ :=
  ∫ y, globalGreen (x,y) * F y ∂domainMeasure D.carrier

local notation "potential" => actualSingularKernelSourcePotential
  D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularKernelSourcePotential_test_pairing
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (φ : SmoothTest Ropen) :
    Integrable (fun x => φ x * potential F x) (domainMeasure D.carrier) ∧
      Integrable (fun y => F y * reading φ y) (domainMeasure D.carrier) ∧
      (∫ x, φ x * potential F x ∂domainMeasure D.carrier) =
        ∫ y, F y * reading φ y ∂domainMeasure D.carrier := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  have hij := actualSingularGreenKernel_source_test_integrable
    D hp hp2 γ a hγ haCont R hR hRreg haR
    K hK hKR F hFK φ
  have hleft (x : Space (m+1)) :
      (∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
        φ x * potential F x := by
    change (∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
      φ x * ∫ y, globalGreen (x,y) * F y ∂domainMeasure D.carrier
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hright : (fun y => ∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier)
      =ᵐ[domainMeasure D.carrier] fun y => F y * reading φ y := by
    filter_upwards [hFK] with y hy
    by_cases hyK : y ∈ K
    · have hfac : (∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
          F y * ∫ x, globalGreen (y,x) * φ x ∂domainMeasure D.carrier := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        rw [actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR x y]
        ring
      rw [hfac,(actualSingularGreenKernel_smooth_source_representation
        D hp hp2 γ a hγ haCont R hR hRreg haR
        y (hKR hyK) φ).2]
      rfl
    · simp only [hy hyK,mul_zero,integral_zero,zero_mul]
  refine ⟨hij.integral_prod_left.congr (Eventually.of_forall hleft),
    hij.integral_prod_right.congr hright,?_⟩
  calc
    _ = ∫ x, ∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier
        ∂domainMeasure D.carrier :=
      integral_congr_ae (Eventually.of_forall fun x => (hleft x).symm)
    _ = ∫ z, globalGreen z * (φ z.1 * F z.2)
        ∂(domainMeasure D.carrier).prod (domainMeasure D.carrier) :=
      (integral_prod _ hij).symm
    _ = ∫ y, ∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier
        ∂domainMeasure D.carrier := integral_prod_symm _ hij
    _ = ∫ y, F y * reading φ y ∂domainMeasure D.carrier := integral_congr_ae hright

 theorem actualSingularKernelSourcePotential_locallyIntegrable
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    LocallyIntegrableOn (potential F) R := by
  have hReg : IsOpen R := hR
  apply (locallyIntegrableOn_iff hReg.isLocallyClosed).mpr
  intro L hLR hL
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact L R hL hReg hLR
  let φ : SmoothTest Ropen := ⟨χ,hχ,hχc,hχR⟩
  have ht := (actualSingularKernelSourcePotential_test_pairing
    D hp hp2 γ a hγ haCont R hR hRreg haR
    K hK hKR F hFK φ).1
  have hμ : (domainMeasure D.carrier).restrict L = (volume : Measure (Space (m+1))).restrict L := by
    rw [domainMeasure,Measure.restrict_restrict hL.measurableSet,
      inter_eq_left.mpr (hLR.trans hRΩ)]
  have hh := ht.restrict (s := L)
  rw [hμ] at hh
  apply hh.congr
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  change χ x * potential F x = potential F x
  rw [hχone (hLV hx),one_mul]

 theorem actualSingularGreenKernel_source_rows_integrable_on_compact_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ R) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict L,
      Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier) := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact L R hL hR hLR
  let φ : SmoothTest Ropen := ⟨χ,hχ,hχc,hχR⟩
  have hij := actualSingularGreenKernel_source_test_integrable
    D hp hp2 γ a hγ haCont R hR hRreg haR
    K hK hKR F hFK φ
  have hμ : (domainMeasure D.carrier).restrict L = (volume : Measure (Space (m+1))).restrict L := by
    rw [domainMeasure,Measure.restrict_restrict hL.measurableSet,
      inter_eq_left.mpr (hLR.trans hRΩ)]
  have hh := ae_restrict_of_ae (s := L) hij.prod_right_ae
  rw [hμ] at hh
  filter_upwards [hh,ae_restrict_mem hL.measurableSet] with x hx hxL
  have hχx : φ x = 1 := hχone (hLV hxL)
  simpa only [hχx,one_mul] using hx

end WeightedCalderon.SingularSource
end
