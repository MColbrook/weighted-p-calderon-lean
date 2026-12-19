module
public import AnnularGreenCutoffPairing
public import Proof.CalderonN.GreenSourceCutoff

/-! Actual cutoff source identity from the annular Green interface.
Adapted from pinned BSD-3-Clause OpenAICalderon GreenSourceCutoff.
The genuine source separation and true plateau germ yield a local harmonic
background and discharge the Laplacian-support condition. No column L1,
inverse or desired estimate premise. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN CalderonN.Elliptic Set Filter MeasureTheory Metric
open scoped ContDiff Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ} [NeZero n]

theorem green_cutoff_source_identity
    {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : (MetricField n)} (hg : SmoothMetric Ω g)
    {G : (X n) × (X n) → ℝ} (hG : AnnularGreenGerm Ω g G) {y : (X n)} (hy : y ∈ Ω)
    {B : Set (X n)} (hB : IsOpen B) (hBΩ : B ⊆ Ω)
    {a : (X n) → (Mat n)} (ha : ContDiff ℝ ∞ a) (hs : ∀ i j x, a x i j = a x j i)
    (haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : (Mat n))) B)
    {χ b f : (X n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχB : tsupport χ ⊆ B)
    (hχy : χ y = 1) (hχnear : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ))
    (hyf : y ∉ tsupport f) (hχf : EqOn χ (fun _ => 1) (Function.support f))
    (hb : ContDiff ℝ ∞ b) (hbEq : EqOn (negativeBallDivergence a b) f (tsupport χ))
    (hSource : IntegrableOn (fun x => G (x,y) * f x) B)
    (hError : IntegrableOn (fun x => G (x,y) * greenSourceCutoffError a χ b x) B) :
    (∫ x in B, G (x,y) * f x) =
      b y - ∫ x in B, G (x,y) * greenSourceCutoffError a χ b x := by
  let u (x : (X n)) := χ x*b x
  have hu : ContDiff ℝ ∞ u := hχ.mul hb
  have huSupp : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
  have huc : HasCompactSupport u := hχc.mono (fun x hx => by
    intro hz
    exact hx (by simp [u,show χ x = 0 from hz]))
  have hyB : y ∈ B := hχB (subset_tsupport χ (by change χ y ≠ 0;rw [hχy];exact one_ne_zero))
  have hfNear : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hyf] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  obtain ⟨r,hr,hNear⟩ := Metric.mem_nhds_iff.mp
    ((hχnear.and (hB.mem_nhds hyB)).and hfNear)
  have hbHarmonic : Harmonic (ball y r) g b := by
    refine ⟨hb.contDiffOn,?_⟩
    intro x hx
    have hχx : χ x = 1 := (hNear hx).1.1
    have hxB : x ∈ B := (hNear hx).1.2
    have hfx : f x = 0 := (hNear hx).2
    have hxχ : x ∈ tsupport χ :=
      subset_tsupport χ (by change χ x ≠ 0;rw [hχx];exact one_ne_zero)
    have hCoeff : a =ᶠ[𝓝 x] fun z => (fun i j => divergenceCoeff g z i j : Mat n) :=
      Filter.mem_of_superset (hB.mem_nhds hxB) (fun z hz => haG hz)
    have hDiv := negativeBallDivergence_eq_neg_laplace_density hΩ hg hb
      (hBΩ hxB) hCoeff
    have hz : (-laplace g b x)*chartVolume g x = 0 :=
      hDiv.symm.trans ((hbEq hxχ).trans hfx)
    have hρ : chartVolume g x ≠ 0 :=
      (Real.sqrt_pos.mpr (hg.2 x (hBΩ hxB)).det_pos).ne'
    exact neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hρ)
  have huGerm : u =ᶠ[𝓝 y] b := by
    filter_upwards [hχnear] with x hx
    change χ x*b x = b x
    rw [hx,one_mul]
  have hSep := laplace_support_avoids_pole_of_harmonic_germ isOpen_ball
    (mem_ball_self hr) hbHarmonic huGerm
  have hLaw := hG.2.2 y hy u hu huc (huSupp.trans (hχB.trans hBΩ)) hSep
  change (∫ x in Ω, G (x,y) * (-laplace g u x) * chartVolume g x) = χ y*b y at hLaw
  rw [hχy,one_mul] at hLaw
  have hRestrict : (∫ x in Ω, G (x,y) * (-laplace g u x) * chartVolume g x) =
      ∫ x in B, G (x,y) * (-laplace g u x) * chartVolume g x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hBΩ
    intro x hx
    have hxU : x ∉ tsupport u := fun ht => hx.2 (hχB (huSupp ht))
    have hzero : laplace g u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hxU (tsupport_laplace_subset g u ht))
    simp [hzero]
  rw [hRestrict] at hLaw
  have hFn (x : (X n)) (hx : x ∈ B) :
      G (x,y) * (-laplace g u x) * chartVolume g x =
        G (x,y)*f x + G (x,y)*greenSourceCutoffError a χ b x := by
    have ha' : a =ᶠ[𝓝 x] fun z => (fun i j => divergenceCoeff g z i j : (Mat n)) :=
      Filter.mem_of_superset (hB.mem_nhds hx) (fun z hz => haG hz)
    have hEq := negativeBallDivergence_eq_neg_laplace_density hΩ hg hu (hBΩ hx) ha'
    rw [mul_assoc, ← hEq, negativeBallDivergence_mul_eq ha hs hχ hb, mul_add]
    have hbf : χ x * negativeBallDivergence a b x = χ x * f x := by
      by_cases h : x ∈ tsupport χ
      · rw [hbEq h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    rw [hbf]
    have hf : χ x*f x = f x := by
      by_cases h : x ∈ Function.support f
      · rw [hχf h,one_mul]
      · simp only [Function.notMem_support.mp h,mul_zero]
    rw [hf]
  rw [setIntegral_congr_fun hB.measurableSet hFn,integral_add hSource hError] at hLaw
  linarith


end WeightedCalderon.GreenSource
end
