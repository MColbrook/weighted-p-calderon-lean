module
public import AnnularGreenHarmonic
public import Proof.CalderonN.LocalChartExtension

/-! Actual restriction and metric-germ transport of ANNULAR Green data. Adapted from the pinned BSD-3-Clause OpenAICalderon LocalChartExtension.restrict_congr_metric, discarding the column-L1 transport and proving the genuine Laplacian-support separation via global compact-test locality. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter MeasureTheory
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {dim : ℕ}

theorem AnnularGreenGerm.restrict_congr_metric
    {U V : Set (X dim)} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {g G : (MetricField dim)} (hg : SmoothMetric U g) (hEq : EqOn g G V)
    {K : (X dim) × (X dim) → ℝ} (hK : AnnularGreenGerm U g K) : AnnularGreenGerm V G K := by
  have hOff : OffDiagonal V ⊆ OffDiagonal U :=
    fun _ hp => ⟨hVU hp.1,hVU hp.2.1,hp.2.2⟩
  refine ⟨hK.1.mono hOff,fun p hp => hK.2.1 p (hOff hp),fun y hy => ?_⟩
  have hDist := hK.2.2 y (hVU hy)
  intro φ hφ hφc hφV hSep
  have hLap : laplace g φ = laplace G φ := by
    funext x
    by_cases hx : x ∈ V
    · exact laplace_congrOn hV hEq (fun _ _ => rfl) hx
    · have hz (q : MetricField dim) : laplace q φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hφV (tsupport_laplace_subset q φ h)))
      rw [hz g,hz G]
  have hSepg : y ∉ tsupport (laplace g φ) := by rw [hLap];exact hSep
  let F (x : (X dim)) := K (x,y) * (-laplace g φ x) * Real.sqrt (g x).det
  have hF (x : (X dim)) (hx : x ∉ V) : F x = 0 := by
    have hs := (density_times_laplace_of_compact_test hU hg hφ hφc (hφV.trans hVU)).2.2
    have hzero : chartVolume g x * laplace g φ x = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun z => chartVolume g z * laplace g φ z) (fun hs' => hx (hφV (hs hs')) :
        x ∉ tsupport (fun z => chartVolume g z * laplace g φ z))
    have hF' : F x = -(K (x,y) * (chartVolume g x * laplace g φ x)) := by
      simp only [F,chartVolume]
      ring
    rw [hF',hzero,mul_zero,neg_zero]
  calc
    _ = ∫ x in V, F x := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      have hl := laplace_congrOn hV hEq (fun _ _ => rfl) hx (f := φ)
      simp only [F,hEq hx,hl,chartVolume]
    _ = ∫ x, F x := setIntegral_eq_integral_of_forall_compl_eq_zero hF
    _ = ∫ x in U, F x := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hF x (fun hxV => hx (hVU hxV)))).symm
    _ = φ y := hDist φ hφ hφc (hφV.trans hVU) hSepg


end WeightedCalderon.GreenSource
end
