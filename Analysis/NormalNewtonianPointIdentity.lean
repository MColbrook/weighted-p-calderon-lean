module
public import NewtonianLocalPointIdentity
public import NormalNewtonianResidual
public import NormalLogMetricSymmetry
import Mathlib.Tactic

/-! Constructed n>=3 compact-pole normal Newtonian point law and uniform
power residual. The metric, actual normal coordinates, frame, Taylor budgets
and coefficient germs are derived internally. No point-law, inverse or
normal-coordinate certificate is a caller input.
Codex AI; attributed normal geometry and Newtonian tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology BigOperators Distributions
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => X n

theorem exists_normalNewtonian_constructed_point_identity
    (hn : 3≤n) (g : MetricField n) (hg : SmoothMetric univ g)
    (Y Ω : Set E) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y⊆Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : E×E → E) (r C : ℝ),
      0<R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧
      0<r ∧ 0≤C ∧
      (∀ q∈Y,∀ z∈closedBall (0 : E) r,z≠0 →
        |newtonianCoefficientResidual
          (fun i j w => normalLogCoefficientFamily g
            (fun q => smoothMetricFrame (g q)) expMap (q,w) i j-
            (if i=j then 1 else 0)) z|≤C/‖z‖^(n-2)) ∧
      ∀ q∈Y,∀ phi : 𝓓(⟨ball (0 : E) r,isOpen_ball⟩,ℝ),
        (∫ x,fundamentalSolution n x*scalarMatrixNegativeDivergence
          (fun i j w => normalLogCoefficientFamily g
            (fun q => smoothMetricFrame (g q)) expMap (q,w) i j) phi x)=
          phi 0+∫ x,newtonianCoefficientResidual
            (fun i j w => normalLogCoefficientFamily g
              (fun q => smoothMetricFrame (g q)) expMap (q,w) i j-
              (if i=j then 1 else 0)) x*phi x := by
  have hgEntries (i j : I n) : ContDiff ℝ ∞ (fun x => g x i j) :=
    contDiffOn_univ.mp (hg.1 i j)
  let e : Frame n := fun q => smoothMetricFrame (g q)
  have he (i : I n) : ContDiff ℝ ∞ (fun q => e q i) :=
    normalLogCanonicalFrame_smooth g hg i
  obtain ⟨L,hL,hEll⟩ := exists_normalLog_elliptic_on_compact g hg (closure Ω) hcΩ
  obtain ⟨R,expMap,hR,hExp,hN⟩ := exists_normalLog_coordinates g hg Y Ω hY hΩ hYΩ
  have hEllΩ : Elliptic Ω L g :=
    ⟨fun i j => (hEll.1 i j).mono subset_closure,
      fun q hq => hEll.2 q (subset_closure hq)⟩
  obtain ⟨r,B,hr,hB,hTube,hBounds⟩ :=
    exists_normalLogCoefficientFamily_uniform_taylor hΩ hEllΩ hL hgEntries e he
      hExp hN Y hY (Subset.refl _) hYΩ
      (fun q hq => normalLogCanonicalFrame_orthonormal g hg q)
  obtain ⟨D,hD,hResidual⟩ := exists_newtonian_coefficient_residual_power_bound hn
  let C : ℝ := D*B
  have hC : 0≤C := mul_nonneg hD hB
  have hLocal (q : E) :
      IsOpen {z : E | 0<(normalLogMetricFamily g e expMap (q,z)).det} :=
    (isOpen_normalLogMetricFamily_positive g hgEntries e he expMap hExp).preimage
      (continuous_const.prodMk continuous_id)
  have hSmooth (q : E) (i j : I n) : ContDiffOn ℝ ∞
      (fun z => normalLogCoefficientFamily g e expMap (q,z) i j-(if i=j then 1 else 0))
      {z : E | 0<(normalLogMetricFamily g e expMap (q,z)).det} := by
    have hf : ContDiffOn ℝ ∞
        (fun z => normalLogCoefficientFamily g e expMap (q,z) i j)
        {z : E | 0<(normalLogMetricFamily g e expMap (q,z)).det} :=
      (contDiffOn_normalLogCoefficientFamily g hgEntries e he expMap hExp i j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => hz)
    exact hf.sub contDiffOn_const
  have hDer (q : E) (hq : q∈Y) (z : E) (hz : z∈closedBall (0 : E) r)
      (k i j : I n) :
      |PDE.partialDeriv k
        (fun w => normalLogCoefficientFamily g e expMap (q,w) i j-(if i=j then 1 else 0)) z|≤
        B*‖z‖ := by
    rw [normalLogCoefficientFamily_partial_sub_identity g hgEntries e he expMap hExp
      q z (hTube ⟨hq,hz⟩) k i j]
    simpa only [norm_axis,mul_one] using (hBounds q hq z hz i j).2 (axis k)
  refine ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,?_,?_⟩
  · intro q hq z hz hz0
    apply hResidual _ B hB z hz0
    · intro i j
      exact ((hSmooth q i j).contDiffAt ((hLocal q).mem_nhds (hTube ⟨hq,hz⟩))).differentiableAt (by simp)
    · exact fun i j => (hBounds q hq z hz i j).1
    · exact fun i j => hDer q hq z hz i i j
  · intro q hq phi
    let b : I n → I n → E → ℝ := fun i j z =>
      normalLogCoefficientFamily g e expMap (q,z) i j-(if i=j then 1 else 0)
    have hSym (i j : I n) (z : E)
        (hz : z∈{w : E | 0<(normalLogMetricFamily g e expMap (q,w)).det}) :
        b i j z=b j i z := by
      have hsym := normalLogCoefficientFamily_entry_symm g
        (fun x => hg.2 x (mem_univ x)) e expMap q z i j
      dsimp only [b]
      rw [hsym]
      by_cases hij : i=j
      · subst j
        rfl
      · simp only [hij,Ne.symm hij,ite_false]
    have hPoint := local_newtonian_quadratic_matrix_compact_point_identity
      hn {z : E | 0<(normalLogMetricFamily g e expMap (q,z)).det} (hLocal q)
      b (hSmooth q) hSym r B hr hB
      (fun z hz => hTube ⟨hq,hz⟩)
      (fun z hz i j => (hBounds q hq z hz i j).1)
      (fun z hz k i j => hDer q hq z hz k i j) phi
    have hCoeff : (fun i j w => (if i=j then (1 : ℝ) else 0)+b i j w)=
        fun i j w => normalLogCoefficientFamily g e expMap (q,w) i j := by
      funext i j w
      dsimp only [b]
      ring
    rw [hCoeff] at hPoint
    exact hPoint

end WeightedCalderon.DistributionRegularity
