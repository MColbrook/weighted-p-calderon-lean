module

public import SmoothCappedChartFlux
public import SmoothReferencePositionPrimitive

/-! CONSTRUCTED globally smooth reference flux for the literal capped source.
The raw Piola flux is only smooth on its actual open target. True compact
joint localization constructs a smooth whole-space flux agreeing on an
entire position neighborhood and state ball. The actual smooth datum
reference is then composed into it. Values and ALL Frechet rows agree
with the literal raw reference on the displayed core; no global raw
extension or derivative certificate is supplied. Higher smoothness here
is a fixed-cap construction witness, not a uniform higher-jet budget.
Reuse attributed actual smooth target calculus/localization and compact
C1 jets. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Filter
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smooth_capped_normal_reference_flux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n))
    (hr : ContDiff ℝ ∞ r) (k : Fin n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target) (R : ℝ) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ K⊆V ∧ V⊆E.target ∧ ContDiff ℝ ∞ G ∧
      (∀ y∈V,∀ s : ℝ,|s|≤R →
        G (y,s)=cappedUnshiftedChartFlux E p ε L b
          (y,r y+s • EuclideanSpace.single k 1)) ∧
      (∀ y∈V,∀ s : ℝ,|s|<R →
        fderiv ℝ G (y,s)=
          fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r k) (y,s)) := by
  let T := cappedUnshiftedChartFlux E p ε L b
  have hT := contDiffOn_infty_cappedUnshiftedChartFlux E hE hEi p ε L hε hL b hb
  have hT0 : T (0,0)=0 := by
    simp only [T,cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,
      map_zero,cappedRegularizedFlux,add_zero,smul_zero]
  obtain ⟨B,hB,hBudget⟩ := exists_actual_compact_C1_jet_bound K univ hK isOpen_univ
    (subset_univ K) r ((hr.of_le (by simp) : ContDiff ℝ 1 r).contDiffOn)
  let S : ℝ := B+|R|+2
  obtain ⟨V0,F,C,hV0,hKV0,hV0t,hF,_hFc,_hLip,_hF0,heqF,_hdF⟩ :=
    exists_actual_smooth_compact_joint_flux_localization K E.target hK E.open_target hKt
      T hT hT0 S
  let G := normalReferenceFlux F r k
  have hG : ContDiff ℝ ∞ G := by
    exact hF.comp (contDiff_fst.prodMk
      ((hr.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))
  let V := V0∩{y | ‖r y‖<B+1}
  have hV : IsOpen V := hV0.inter (isOpen_lt hr.continuous.norm continuous_const)
  have hKV : K⊆V := fun y hy => ⟨hKV0 hy,(hBudget y hy).1.trans_lt (by linarith)⟩
  have hstate (y : EuclideanSpace ℝ (Fin n)) (hy : y∈V)
      (s : ℝ) (hs : |s|≤R) :
      ‖r y+s • EuclideanSpace.single k 1‖<S := by
    have hsR : |s|≤|R| := hs.trans (le_abs_self R)
    have hn : ‖s • EuclideanSpace.single k (1 : ℝ)‖=|s| := by
      simp only [norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one]
    have hsum := norm_add_le (r y) (s • EuclideanSpace.single k 1)
    rw [hn] at hsum
    have hyr : ‖r y‖<B+1 := hy.2
    dsimp only [S]
    linarith only [hsum,hyr,hsR]
  have hvalue (y : EuclideanSpace ℝ (Fin n)) (hy : y∈V)
      (s : ℝ) (hs : |s|≤R) :
      G (y,s)=T (y,r y+s • EuclideanSpace.single k 1) :=
    heqF y hy.1 _ (hstate y hy s hs).le
  refine ⟨V,G,hV,hKV,(fun y hy => hV0t hy.1),hG,hvalue,?_⟩
  intro y hy s hs
  have hball : s∈Metric.ball (0 : ℝ) R := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hs
  have hlocal : G=ᶠ[𝓝 (y,s)] normalReferenceFlux T r k := by
    filter_upwards [(hV.prod Metric.isOpen_ball).mem_nhds ⟨hy,hball⟩] with z hz
    exact hvalue z.1 hz.1 z.2 (by
      exact (show |z.2|<R by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
        using hz.2).le)
  exact hlocal.fderiv_eq

end WeightedCalderon.CriticalRegularity
