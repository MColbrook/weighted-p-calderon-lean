module

public import SourceExtension
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Genuine compact C-infinity Lipschitz localization of a position-dependent flux.
A map is only required C-infinity on the actual open position window, at EVERY
state value. True smooth cutoffs construct a globally C-infinity, compactly
supported and hence globally Lipschitz joint map, agreeing with the
original on a WHOLE position neighborhood and the entire prescribed
state ball. Actual Frechet derivatives agree on the open state ball.
Zero at the joint origin is preserved literally. No global extension,
Lipschitz constant, coefficient bound or PDE certificate is assumed.
Reuse: attributed compact-neighborhood smooth cutoffs (EllipticPdes /
Mathlib), and the already checked ParametricLocal zero-extension argument
adapted to arbitrary state dimension and finite order. Codex AI
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem contDiff_infty_position_cutoff_smul
    {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (O : Set E) (hO : IsOpen O) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (T : E×G → H) (hT : ContDiffOn ℝ ∞ T (O ×ˢ (univ : Set G))) :
    ContDiff ℝ ∞ (fun z : E×G => χ z.1 • T z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 ∈ O
  · exact (hχ.comp contDiff_fst).contDiffAt.smul
      (hT.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩))
  · have houtside : z.1 ∉ tsupport χ := fun h => hz (hχO h)
    have hχzero : χ =ᶠ[𝓝 z.1] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds houtside] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have hlift : (fun y : E×G => χ y.1) =ᶠ[𝓝 z] (fun _ => 0) :=
      (continuous_fst.tendsto z).eventually hχzero
    have hzero : (fun y : E×G => χ y.1 • T y) =ᶠ[𝓝 z] (fun _ => (0 : H)) := by
      filter_upwards [hlift] with y hy
      simp only [hy,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

theorem exists_actual_smooth_compact_joint_flux_localization
    {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K O : Set E) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (T : E×G → H) (hT : ContDiffOn ℝ ∞ T (O ×ˢ (univ : Set G)))
    (hT0 : T (0,0)=0) (R : ℝ) :
    ∃ (V : Set E) (J : E×G → H) (C : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ ContDiff ℝ ∞ J ∧ HasCompactSupport J ∧
      LipschitzWith C J ∧ J 0=0 ∧
      (∀ y ∈ V,∀ z : G,‖z‖ ≤ R → J (y,z)=T (y,z)) ∧
      (∀ y ∈ V,∀ z : G,‖z‖ < R → fderiv ℝ J (y,z)=fderiv ℝ T (y,z)) := by
  obtain ⟨χ,V,hχ,hχc,hχO,hV,hKV,hVO,hχone,_hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  obtain ⟨β,S,hβ,hβc,_hβO,_hS,hBS,_hSU,hβone,_hβrange⟩ :=
    Extension.exists_cutoff_one_near_compact (Metric.closedBall (0 : G) R) univ
      (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
  let J : E×G → H := fun z => β z.2 • (χ z.1 • T z)
  have hJ : ContDiff ℝ ∞ J :=
    ((hβ.of_le (by simp)).comp contDiff_snd).smul
      (contDiff_infty_position_cutoff_smul O hO χ (hχ.of_le (by simp)) hχO T hT)
  have hsupp : Function.support J ⊆ tsupport χ ×ˢ tsupport β := by
    intro z hz
    constructor
    · by_contra hn
      exact hz (by simp only [J,image_eq_zero_of_notMem_tsupport hn,zero_smul,smul_zero])
    · by_contra hn
      exact hz (by simp only [J,image_eq_zero_of_notMem_tsupport hn,zero_smul])
  have htsupp : tsupport J ⊆ tsupport χ ×ˢ tsupport β :=
    closure_minimal hsupp ((isClosed_tsupport χ).prod (isClosed_tsupport β))
  have hJc : HasCompactSupport J :=
    (hχc.prod hβc).of_isClosed_subset (isClosed_tsupport J) htsupp
  obtain ⟨C,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hJc hJ (by norm_num)
  have heq : ∀ y ∈ V,∀ z : G,‖z‖ ≤ R → J (y,z)=T (y,z) := by
    intro y hy z hz
    have hzS : z ∈ S := hBS (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    simp only [J,hχone hy,hβone hzS,one_smul]
  refine ⟨V,J,C,hV,hKV,hVO,hJ,hJc,hLip,?_,heq,?_⟩
  · change β (0 : G) • (χ (0 : E) • T ((0 : E),(0 : G)))=0
    rw [hT0,smul_zero,smul_zero]
  · intro y hy z hz
    have hlocal : J =ᶠ[𝓝 (y,z)] T := by
      have hball : z ∈ Metric.ball (0 : G) R := by
        simpa only [Metric.mem_ball,dist_zero_right] using hz
      filter_upwards [(hV.prod Metric.isOpen_ball).mem_nhds ⟨hy,hball⟩] with w hw
      exact heq w.1 hw.1 w.2 (le_of_lt (by
        simpa only [Metric.mem_ball,dist_zero_right] using hw.2))
    exact hlocal.fderiv_eq

end WeightedCalderon.CriticalRegularity
