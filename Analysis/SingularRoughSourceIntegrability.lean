module

public import SingularGreenRepresentation
public import PositiveKernelSourceIntegrability
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Actual joint singular Green/source/test integrability for arbitrary
compact L2 data, including across the pole and in dimension two. The actual
positive kernel, full compact-smooth inverse representation and a constructed
cutoff dominate the integrand; no rough-source or pole-L2 certificate.
Author: Codex AI. This adapts the already checked
superquadratic domination proof to the genuine constrained singular inverse;
attributed Mathlib integration and actual prior source/reading proofs reused. -/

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
 theorem actualSingularGreenKernel_source_test_integrable
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (φ : SmoothTest Ropen) :
    Integrable (fun z : Space (m+1) × Space (m+1) =>
      globalGreen z * (φ z.1 * F z.2))
      ((domainMeasure D.carrier).prod (domainMeasure D.carrier)) := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) :=
    ⟨by
      change (volume : Measure (Space (m+1))).restrict (D.carrier : Set (Space (m+1))) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨b,hb⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (tsupport (φ : Space (m+1) → ℝ)) R φ.hasCompactSupport hR φ.tsupport_subset
  let θ : SmoothTest Ropen :=
    (|b|+1) • (⟨χ,hχ,hχc,hχR⟩ : SmoothTest Ropen)
  have hdom (x : Space (m+1)) : |φ x| ≤ θ x := by
    change |φ x| ≤ (|b|+1) * χ x
    by_cases hx : x ∈ tsupport (φ : Space (m+1) → ℝ)
    · rw [hχone (hLV hx),mul_one]
      calc
        |φ x| ≤ b := by simpa only [Real.norm_eq_abs] using hb x
        _ ≤ |b|+1 := (le_abs_self _).trans (by linarith)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact mul_nonneg (by positivity) (hχrange x).1
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((smooth θ).continuousOn.mono hKR)
  have hcol (y : Space (m+1)) (hy : y ∈ K) :
      Integrable (fun x => globalGreen (x,y) * θ x) (domainMeasure D.carrier) ∧
        (∫ x, globalGreen (x,y) * θ x ∂domainMeasure D.carrier) ≤ B := by
    have hr := actualSingularGreenKernel_smooth_source_representation
      D hp hp2 γ a hγ haCont R hR hRreg haR
      y (hKR hy) θ
    have he : (fun x => globalGreen (y,x) * θ x) =ᵐ[domainMeasure D.carrier]
        fun x => globalGreen (x,y) * θ x := by
      filter_upwards with x
      rw [actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR y x]
    refine ⟨hr.1.congr he,?_⟩
    calc
      _ = ∫ x, globalGreen (y,x) * θ x ∂domainMeasure D.carrier :=
        (integral_congr_ae he).symm
      _ = reading θ y := hr.2
      _ ≤ |reading θ y| := le_abs_self _
      _ ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy
  have hFI : Integrable (F : Space (m+1) → ℝ) (domainMeasure D.carrier) :=
    (Lp.memLp F).integrable (by norm_num)
  have ht := positive_kernel_source_test_integrable (domainMeasure D.carrier) globalGreen
    (actualSingularGreenKernel_measurable D hp hp2 γ a hγ haCont R hR hRreg haR).aestronglyMeasurable
    (fun z => actualSingularGreenKernel_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR z)
    K F φ θ hFI hFK φ.continuous.aestronglyMeasurable θ.continuous.aestronglyMeasurable hdom B hcol
  exact ht.congr (Eventually.of_forall fun z => by ring)

end WeightedCalderon.SingularSource
end
