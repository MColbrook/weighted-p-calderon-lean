module
public import CompactPositiveMatrixEllipticity
public import MetricNativeDistributionOperators
import Mathlib.Tactic

/-! True globally smooth SPD metric coefficients have actual native L-infinity
classes and DERIVED uniform ellipticity on each relatively compact open domain.
All positive dimensions, including two, are retained. No band or realization
certificate is supplied. New assembly: Codex AI; earlier
attributed compact ellipticity and actual Lp constructors are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace.GraphSpace
open scoped ContDiff Topology ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_globalMetric_native_coefficient_data
    (Ω : Opens E) (hΩc : IsCompact (closure (Ω : Set E)))
    (g : MetricField n) (hg : SmoothMetric univ g) :
    ∃ (alpha : ℝ) (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)),
      AEUniformlyElliptic A alpha ∧
      ∀ i j,(A i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)]
        (fun x => divergenceCoeff g x i j) := by
  let a : E → Matrix (Fin n) (Fin n) ℝ := fun x i j => divergenceCoeff g x i j
  have ha : Continuous a :=
    continuous_pi fun i => continuous_pi fun j =>
      (contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg i j)).continuous
  have hpos (x : E) (_hx : x ∈ closure (Ω : Set E)) : (a x).PosDef :=
    divergenceMatrix_posDef g x (hg.2 x (mem_univ x))
  obtain ⟨lo,hi,he⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (closure (Ω : Set E)) hΩc a ha.continuousOn hpos
  have heΩ := he.mono_set (show (Ω : Set E) ⊆ closure (Ω : Set E) from subset_closure)
  exact ⟨lo,genericMatrixEntryLp Ω ha heΩ,
    genericMatrixEntryLp_elliptic Ω ha heΩ,genericMatrixEntryLp_ae Ω ha heΩ⟩

end WeightedCalderon.DistributionRegularity
