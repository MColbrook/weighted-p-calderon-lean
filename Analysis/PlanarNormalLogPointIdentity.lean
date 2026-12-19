module
public import PlanarNormalLogConstructedResidual
public import NormalLogMetricSymmetry
public import PlanarLogLocalPointIdentity
public import PlanarLogResidualBound
import Mathlib.Tactic

/-! Actual compact-pole normal-metric logarithm point-source identity.
Normal maps, frames, coefficient budgets and residual caps are all constructed
from the genuine smooth SPD metric and compact geometry. The conclusion is the
literal symmetric original normal coefficient operator, with its actual bounded
rough residual. This is not yet original-coordinate Green comparison.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory CalderonN PotentialTheory
open scoped ContDiff Topology BigOperators Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => X 2

theorem exists_planar_normalLog_constructed_point_identity
    (g : MetricField 2) (hg : SmoothMetric univ g)
    (Y Ω : Set E) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y ⊆ Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : E × E → E) (r C : ℝ),
      0 < R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧
      0 < r ∧ 0 ≤ C ∧
      (∀ q ∈ Y, ∀ z ∈ Metric.closedBall (0 : E) r,
        |planarCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g (fun q => smoothMetricFrame (g q))
            expMap (q,w) i j - (if i = j then 1 else 0)) z| ≤ C) ∧
      ∀ q ∈ Y, ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ Metric.closedBall (0 : E) r →
        (∫ x,fundamentalSolution 2 x *
          scalarMatrixNegativeDivergence
            (fun i j w => normalLogCoefficientFamily g (fun q => smoothMetricFrame (g q))
              expMap (q,w) i j) phi x) =
          phi 0 + ∫ x,planarCoefficientResidual
            (fun i j w => normalLogCoefficientFamily g (fun q => smoothMetricFrame (g q))
              expMap (q,w) i j - (if i = j then 1 else 0)) x * phi x := by
  obtain ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,hTube,hRes⟩ :=
    exists_planar_normalLog_constructed_residual g hg Y Ω hY hΩ hYΩ hcΩ
  let e : Frame 2 := fun q => smoothMetricFrame (g q)
  have hgEntries (i j : I 2) : ContDiff ℝ ∞ (fun q => g q i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  have he (i : I 2) : ContDiff ℝ ∞ (fun q => e q i) :=
    normalLogCanonicalFrame_smooth g hg i
  refine ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,?_,?_⟩
  · intro q hq z hz
    exact planarCoefficientResidual_bound_of_regularized _ z C hC
      (fun eps heps => hRes q hq z hz eps heps)
  · intro q hq phi hphi hc hsupp
    let S : Set E := {z | 0 < (normalLogMetricFamily g e expMap (q,z)).det}
    have hS : IsOpen S :=
      (isOpen_normalLogMetricFamily_positive g hgEntries e he expMap hExp).preimage
        (continuous_const.prodMk continuous_id)
    let b : Fin 2 → Fin 2 → E → ℝ := fun i j z =>
      normalLogCoefficientFamily g e expMap (q,z) i j - (if i = j then 1 else 0)
    have hb (i j : Fin 2) : ContDiffOn ℝ ∞ (b i j) S := by
      have hfixed : ContDiffOn ℝ ∞
          (fun z => normalLogCoefficientFamily g e expMap (q,z) i j) S :=
        (contDiffOn_normalLogCoefficientFamily g hgEntries e he expMap hExp i j).comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => hz)
      exact hfixed.sub contDiffOn_const
    have hSuppS : tsupport phi ⊆ S := fun z hz => hTube ⟨hq,hsupp hz⟩
    have hBound (eps : ℝ) (heps : eps ≠ 0) (z : E) (hz : z ∈ tsupport phi) :
        |planarRegularizedCoefficientResidual b eps z| ≤ C :=
      hRes q hq z (hsupp hz) eps heps
    have hPoint := local_planar_logarithm_matrix_compact_point_identity
      S hS b hb phi hphi hc hSuppS C hC hBound
    have hCoeff : (fun i j w => (if i = j then 1 else 0) + b j i w) =
        (fun i j w => normalLogCoefficientFamily g e expMap (q,w) i j) := by
      funext i j w
      have hsym := normalLogCoefficientFamily_entry_symm g
        (fun x => hg.2 x (mem_univ x)) e expMap q w j i
      dsimp only [b]
      rw [hsym]
      by_cases hij : i = j
      · subst j
        simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij,hji,ite_false,sub_zero,zero_add]
    rw [hCoeff] at hPoint
    exact hPoint

end WeightedCalderon.DistributionRegularity
