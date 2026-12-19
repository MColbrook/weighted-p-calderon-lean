module

public import MetricUnitBallSource
public import GreenColumnSources
public import GreenSourceBallCutoff
public import OffDiagonalSourceIntegrals

/-! Bare GreenGerm smooth-source potentials near the center of a unit
ball. A genuine unshifted variational solve constructs b. The literal
Green law gives T(f)=b+T((1-χ)f)-T(commutator), whose last two genuine
sources vanish on the observation ball. No smooth-potential or native
inverse certificate is an input. Includes dimension two.
Codex AI; attributed pinned OpenAICalderon
cutoff/weak-source calculus and Mathlib integration are reused. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory Metric
open CalderonN
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} [NeZero n]

theorem exists_greenGerm_unitBall_potential_formula
    {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    (hg : SmoothMetric univ g) {G : X n × X n → ℝ}
    (hG : GreenGerm Ω g G) (hBall : ball (0 : X n) 1 ⊆ Ω)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ∃ b : X n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      EqOn (fun x => ∫ y, G (x,y) * f y)
        (fun x => b x + (∫ y, G (x,y) * unitGreenFarSource f y) -
          ∫ y, G (x,y) *
            greenSourceCutoffError (fun z i j => divergenceCoeff g z i j)
              (unitGreenCutoff n) b y)
        (ball (0 : X n) (1/4)) := by
  let a : X n → Mat n := fun z i j => divergenceCoeff g z i j
  let χ := unitGreenCutoff n
  let near : X n → ℝ := fun y => χ y * f y
  let far := unitGreenFarSource f
  obtain ⟨b,hb,hbc,hbeq,_⟩ := exists_metric_fixedBall_classical_source hg f hf hfc
  let e := greenSourceCutoffError a χ b
  have ha : ContDiff ℝ ∞ a :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg i j)
  have hχ : ContDiff ℝ ∞ χ := unitGreenCutoff_smooth
  have hχc : HasCompactSupport χ := unitGreenCutoff_compact
  have hχB : tsupport χ ⊆ ball (0 : X n) (3/4) := unitGreenCutoff_tsupport
  have hBΩ : ball (0 : X n) (3/4) ⊆ Ω :=
    (ball_subset_ball (by norm_num : (3/4 : ℝ) ≤ 1)).trans hBall
  have hgΩ : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),
      fun x _ => hg.2 x (mem_univ _)⟩
  have hnB : tsupport near ⊆ ball (0 : X n) (3/4) :=
    tsupport_mul_subset_left.trans hχB
  have hnc : HasCompactSupport near :=
    hχc.mono (fun x hx hz => hx (mul_eq_zero_of_left hz (f x)))
  have heB : tsupport e ⊆ ball (0 : X n) (3/4) :=
    (greenSourceCutoffError_tsupport_subset a χ b).trans hχB
  have hec : HasCompactSupport e := unitGreenCutoffError_compact a b
  have hes : ContDiff ℝ ∞ e := contDiff_greenSourceCutoffError ha hχ hb
  have hfcFar : HasCompactSupport far := unitGreenFarSource_compact hfc
  have hfFar : ContDiff ℝ ∞ far := unitGreenFarSource_smooth hf
  have hFarΩ : tsupport far ⊆ Ω := (unitGreenFarSource_tsupport f).trans hfs
  refine ⟨b,hb,hbc,?_⟩
  intro x hx
  have hxΩ : x ∈ Ω := hBall (ball_subset_ball (by norm_num : (1/4 : ℝ) ≤ 1) hx)
  have hnI := greenGerm_integrable_compact_column_source hΩ hG near
    (hχ.mul hf).continuous hnc (hnB.trans hBΩ) hxΩ
  have heI := greenGerm_integrable_compact_column_source hΩ hG e
    hes.continuous hec (heB.trans hBΩ) hxΩ
  have hId := green_cutoff_local_source_identity hΩ hgΩ hG hxΩ
    isOpen_ball hBΩ ha (fun i j z => divergenceCoeff_symm hg (mem_univ _) i j)
    (fun z _ => rfl) hχ hχc hχB hb (fun z hz => hbeq (hχB hz))
    hnI.integrableOn heI.integrableOn
  change (∫ y in ball (0 : X n) (3/4), G (y,x) * near y) =
    χ x * b x - ∫ y in ball (0 : X n) (3/4), G (y,x) * e y at hId
  rw [greenGerm_column_set_integral_eq_row hG near _ hnB hBΩ hxΩ,
    greenGerm_column_set_integral_eq_row hG e _ heB hBΩ hxΩ] at hId
  have hχx : χ x = 1 := (unitGreenCutoff_one_germ hx).eq_of_nhds
  rw [hχx,one_mul] at hId
  have hnRow := greenGerm_integrable_compact_source hΩ hG near
    (hχ.mul hf).continuous hnc (hnB.trans hBΩ) hxΩ
  have hfarRow := greenGerm_integrable_compact_source hΩ hG far
    hfFar.continuous hfcFar hFarΩ hxΩ
  have hsplit : (∫ y, G (x,y) * f y) =
      (∫ y, G (x,y) * near y) + ∫ y, G (x,y) * far y := by
    rw [← integral_add hnRow hfarRow]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [near,far,unitGreenFarSource,χ]
    ring
  change (∫ y, G (x,y) * f y) =
    b x + (∫ y, G (x,y) * far y) - ∫ y, G (x,y) * e y
  rw [hsplit,hId]
  ring

theorem contDiffOn_greenGerm_unitBall_potential
    {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    (hg : SmoothMetric univ g) {G : X n × X n → ℝ}
    (hG : GreenGerm Ω g G) (hBall : ball (0 : X n) 1 ⊆ Ω)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, G (x,y) * f y)
      (ball (0 : X n) (1/4)) := by
  obtain ⟨b,hb,hbc,hEq⟩ :=
    exists_greenGerm_unitBall_potential_formula hΩ hg hG hBall f hf hfc hfs
  let a : X n → Mat n := fun z i j => divergenceCoeff g z i j
  let e := greenSourceCutoffError a (unitGreenCutoff n) b
  have ha : ContDiff ℝ ∞ a :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg i j)
  have he : ContDiff ℝ ∞ e :=
    contDiff_greenSourceCutoffError ha unitGreenCutoff_smooth hb
  have hec : HasCompactSupport e := unitGreenCutoffError_compact a b
  have heΩ : tsupport e ⊆ Ω :=
    ((greenSourceCutoffError_tsupport_subset a _ b).trans unitGreenCutoff_tsupport).trans
      ((ball_subset_ball (by norm_num : (3/4 : ℝ) ≤ 1)).trans hBall)
  have hFar := contDiffOn_offDiagonal_source_integral hΩ G hG.1
    (unitGreenFarSource f) (unitGreenFarSource_smooth hf)
    (unitGreenFarSource_compact hfc) ((unitGreenFarSource_tsupport f).trans hfs)
  have hErr := contDiffOn_offDiagonal_source_integral hΩ G hG.1 e he hec heΩ
  have hObsΩ : ball (0 : X n) (1/4) ⊆ Ω :=
    (ball_subset_ball (by norm_num : (1/4 : ℝ) ≤ 1)).trans hBall
  have hFarOn : ContDiffOn ℝ ∞
      (fun x => ∫ y, G (x,y) * unitGreenFarSource f y)
      (ball (0 : X n) (1/4)) :=
    hFar.mono (fun x hx => ⟨hObsΩ hx,
      fun hs => disjoint_left.mp (unitGreenFarSource_plateau f) hx hs⟩)
  have hErrOn : ContDiffOn ℝ ∞
      (fun x => ∫ y, G (x,y) * e y) (ball (0 : X n) (1/4)) :=
    hErr.mono (fun x hx => ⟨hObsΩ hx,
      fun hs => disjoint_left.mp (unitGreenCutoffError_plateau a b) hx hs⟩)
  exact ((hb.contDiffOn.add hFarOn).sub hErrOn).congr hEq

end WeightedCalderon.GreenSource
end
