module

public import GreenGermSourceIntegrability
public import Proof.CalderonN.GreenSourceCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Localized actual Green source identities without a source-support
normalization. This generalizes the pinned green_cutoff_source_identity:
the source is χ f, so χ need not equal one on the full support of f.
The original metric-volume and minus-Laplacian sign are preserved.
The commutator support and column/row integral conversion are derived
from genuine zero germs and true Green symmetry.
Reuse: BSD-3-Clause OpenAICalderon at
606ebcb3305a1780744151f8455e6ab81243e8fc, GreenSourceCutoff.lean;
Mathlib measure/calculus (Apache-2.0). New generalization:
Codex AI. No inverse regularity certificate. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Set Filter MeasureTheory Metric
open CalderonN
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}
local notation "Y" => X n

theorem greenSourceCutoffError_tsupport_subset
    (a : Y → Mat n) (χ b : Y → ℝ) :
    tsupport (greenSourceCutoffError a χ b) ⊆ tsupport χ := by
  apply closure_minimal ?_ (isClosed_tsupport χ)
  intro x hx
  by_contra hnot
  have heq : χ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  exact hx (greenSourceCutoffError_eq_zero heq)

theorem greenGerm_source_column_integral_eq_row
    {Ω : Set Y} {g : MetricField n} {G : Y × Y → ℝ}
    (hG : GreenGerm Ω g G) (f : Y → ℝ) (hs : tsupport f ⊆ Ω)
    {y : Y} (hy : y ∈ Ω) :
    (∫ x, G (x,y) * f x) = ∫ x, G (y,x) * f x := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · by_cases he : x = y
    · subst x
      rfl
    · exact congrArg (fun z : ℝ => z * f x) (hG.2.1 (x,y) ⟨hx,hy,he⟩)
  · have hz : f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
    exact (mul_eq_zero_of_right _ hz).trans (mul_eq_zero_of_right _ hz).symm

theorem green_cutoff_local_source_identity
    {Ω : Set Y} (hΩ : IsOpen Ω) {g : MetricField n} (hg : SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : GreenGerm Ω g G) {y : Y} (hy : y ∈ Ω)
    {B : Set Y} (hB : IsOpen B) (hBΩ : B ⊆ Ω)
    {a : Y → Mat n} (ha : ContDiff ℝ ∞ a)
    (hs : ∀ i j x, a x i j = a x j i)
    (haG : EqOn a (fun z i j => divergenceCoeff g z i j) B)
    {χ b f : Y → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχB : tsupport χ ⊆ B)
    (hb : ContDiff ℝ ∞ b)
    (hbEq : EqOn (negativeBallDivergence a b) f (tsupport χ))
    (hSource : IntegrableOn (fun x => G (x,y) * (χ x * f x)) B)
    (hError : IntegrableOn (fun x => G (x,y) * greenSourceCutoffError a χ b x) B) :
    (∫ x in B, G (x,y) * (χ x * f x)) =
      χ y * b y - ∫ x in B, G (x,y) * greenSourceCutoffError a χ b x := by
  let u (x : Y) := χ x * b x
  have hu : ContDiff ℝ ∞ u := hχ.mul hb
  have huSupp : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
  have huc : HasCompactSupport u := hχc.mono (fun x hx hz =>
    hx (show χ x * b x = 0 from mul_eq_zero_of_left hz (b x)))
  have hLaw := (hG.2.2 y hy).2 u hu huc (huSupp.trans (hχB.trans hBΩ))
  change (∫ x in Ω, G (x,y) * (-laplace g u x) * chartVolume g x) = χ y * b y at hLaw
  have hRestrict :
      (∫ x in Ω, G (x,y) * (-laplace g u x) * chartVolume g x) =
        ∫ x in B, G (x,y) * (-laplace g u x) * chartVolume g x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hBΩ
    intro x hx
    have hxU : x ∉ tsupport u := fun ht => hx.2 (hχB (huSupp ht))
    have hz : laplace g u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hxU (tsupport_laplace_subset g u ht))
    simp [hz]
  rw [hRestrict] at hLaw
  have hFn (x : Y) (hx : x ∈ B) :
      G (x,y) * (-laplace g u x) * chartVolume g x =
        G (x,y) * (χ x * f x) +
          G (x,y) * greenSourceCutoffError a χ b x := by
    have ha' : a =ᶠ[nhds x] (fun z i j => divergenceCoeff g z i j) :=
      Filter.mem_of_superset (hB.mem_nhds hx) (fun z hz => haG hz)
    have hEq := negativeBallDivergence_eq_neg_laplace_density hΩ hg hu (hBΩ hx) ha'
    rw [mul_assoc,← hEq,negativeBallDivergence_mul_eq ha hs hχ hb,mul_add]
    have hbf : χ x * negativeBallDivergence a b x = χ x * f x := by
      by_cases h : x ∈ tsupport χ
      · rw [hbEq h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    rw [hbf]
  rw [setIntegral_congr_fun hB.measurableSet hFn,integral_add hSource hError] at hLaw
  linarith

end WeightedCalderon.GreenSource
end
