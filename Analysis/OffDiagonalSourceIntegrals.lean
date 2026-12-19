module

public import CompactParameterSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Proof.CalderonN.CompactSmoothExtension
public import Proof.CalderonN.GreenWeak

/-! True smooth source integrals away from the actual source support.
A compact product inside the genuine off-diagonal set constructs a
global smooth kernel extension for a common observation neighborhood.
Compact parameter integration and genuine zero source germs give
smoothness and actual integrability. No Green positivity, inverse
regularity or integral-smoothness certificate is used.
Reuse: pinned BSD-3-Clause OpenAICalderon compact smooth extension;
Mathlib and this project's proved dominated compact integral theorem.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}
local notation "Y" => CalderonN.X n

theorem exists_offDiagonal_source_integral_germ
    {Ω : Set Y} (hΩ : IsOpen Ω) (G : Y × Y → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) {x₀ : Y} (hx₀ : x₀ ∈ Ω \ tsupport f) :
    ∃ H : Y × Y → ℝ, ContDiff ℝ ∞ H ∧
      Integrable (fun y => G (x₀,y) * f y) ∧
      (fun x => ∫ y, G (x,y) * f y) =ᶠ[nhds x₀]
        (fun x => ∫ y in tsupport f, H (x,y) * f y) := by
  let K := tsupport f
  have hO : IsOpen (Ω \ K) := hΩ.sdiff (isClosed_tsupport f)
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  let Q := closedBall x₀ (r/2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQO : Q ⊆ Ω \ K := by
    intro x hx
    apply hB
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr))
  have hOff : IsOpen (CalderonN.OffDiagonal Ω) :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl)
  have hQK : Q ×ˢ K ⊆ CalderonN.OffDiagonal Ω := by
    rintro z ⟨hzQ,hzK⟩
    exact ⟨(hQO hzQ).1,hs hzK,
      fun he => (hQO hzQ).2 (he.symm ▸ hzK)⟩
  obtain ⟨H,hH,_hHc,W,_hW,hQKW,_hWOff,hHG⟩ :=
    CalderonN.exists_contDiff_extension_near_compact hOff
      (hQ.prod hfc) hQK hG
  have heq (x : Y) (hx : x ∈ Q) (y : Y) :
      G (x,y) * f y = H (x,y) * f y := by
    by_cases hy : y ∈ K
    · have hpoint : H (x,y) = G (x,y) := hHG (hQKW ⟨hx,hy⟩)
      exact congrArg (fun z : ℝ => z * f y) hpoint.symm
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero]
  have hxQ : x₀ ∈ Q := mem_closedBall_self (half_pos hr).le
  have hInt : Integrable (fun y => H (x₀,y) * f y) := by
    have hc : Continuous (fun y : Y => H (x₀,y) * f y) :=
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).mul hf.continuous
    exact hc.integrable_of_hasCompactSupport
      (hfc.mono (fun y hy hfy => hy (mul_eq_zero_of_right (H (x₀,y)) hfy)))
  refine ⟨H,hH,hInt.congr (Eventually.of_forall fun y => (heq x₀ hxQ y).symm),?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))]
    with x hx
  calc
    _ = ∫ y, H (x,y) * f y :=
      integral_congr_ae (Eventually.of_forall fun y => heq x (ball_subset_closedBall hx) y)
    _ = ∫ y in tsupport f, H (x,y) * f y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

theorem contDiffOn_offDiagonal_source_integral
    {Ω : Set Y} (hΩ : IsOpen Ω) (G : Y × Y → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, G (x,y) * f y) (Ω \ tsupport f) := by
  intro x hx
  obtain ⟨H,hH,hInt,hEq⟩ :=
    exists_offDiagonal_source_integral_germ hΩ G hG f hf hfc hs hx
  have hJ : ContDiff ℝ ∞ (fun x => ∫ y in tsupport f, H (x,y) * f y) :=
    Parametric.contDiff_compactIntegral
      (fun z : Y × Y => H z * f z.2)
      (hH.mul (hf.comp contDiff_snd)) (tsupport f) hfc
  exact (hJ.contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt

theorem integrable_offDiagonal_source_integral
    {Ω : Set Y} (hΩ : IsOpen Ω) (G : Y × Y → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) {x : Y} (hx : x ∈ Ω \ tsupport f) :
    Integrable (fun y => G (x,y) * f y) := by
  obtain ⟨H,hH,hInt,hEq⟩ :=
    exists_offDiagonal_source_integral_germ hΩ G hG f hf hfc hs hx
  exact hInt

end WeightedCalderon.GreenSource
end
