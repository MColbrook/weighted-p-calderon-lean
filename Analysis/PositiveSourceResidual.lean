module

public import EuclideanPoleCutoffs
public import CompactTestSources

/-! A purely proved positive-functional residual lemma on actual compact
smooth Euclidean test functions. Two positive linear functionals agreeing
on sources away from q differ by a scalar multiple of evaluation at q.
The shrinking-cutoff argument adapts NativeCapGreenKernel's evaluation
residual proof, Cârstea/Oksanen, OpenAI Calderon commit
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause.
Here an actual compact cutoff envelope replaces the manifold constant
source, so no compactness of the entire open domain is assumed.
This is an algebraic/analytic auxiliary theorem; the actual DJ inverse
and kernel functionals are instantiated separately.
New proof/adaptation: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev Topology

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

 def smoothTestMul (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (φ : SmoothTest Ω) : SmoothTest Ω where
  toFun x := f x * φ x
  contDiff' := hf.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

 theorem positive_source_functional_abs_bound
    (L : SmoothTest Ω →ₗ[ℝ] ℝ)
    (hL : ∀ φ : SmoothTest Ω, (∀ x ∈ Ω, 0 ≤ φ x) → 0 ≤ L φ)
    (φ χ : SmoothTest Ω) (ε : ℝ)
    (hbound : ∀ x ∈ Ω, |φ x| ≤ ε * χ x) : |L φ| ≤ ε * L χ := by
  have hu := hL (ε • χ - φ) (by
    intro x hx
    change 0 ≤ ε * χ x - φ x
    exact sub_nonneg.mpr ((le_abs_self _).trans (hbound x hx)))
  have hl := hL (φ + ε • χ) (by
    intro x hx
    change 0 ≤ φ x + ε * χ x
    have hb := (abs_le.mp (hbound x hx)).1
    linarith)
  simp only [map_sub,map_add,map_smul,smul_eq_mul,RingHom.id_apply] at hu hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

 theorem positive_source_residual_zero_of_value_zero
    (L M : SmoothTest Ω →ₗ[ℝ] ℝ)
    (hL : ∀ φ : SmoothTest Ω, (∀ x ∈ Ω, 0 ≤ φ x) → 0 ≤ L φ)
    (hM : ∀ φ : SmoothTest Ω, (∀ x ∈ Ω, 0 ≤ φ x) → 0 ≤ M φ)
    (q : Space n) (hq : q ∈ Ω)
    (haway : ∀ φ : SmoothTest Ω, q ∉ tsupport (φ : Space n → ℝ) → L φ = M φ)
    (φ : SmoothTest Ω) (hφq : φ q = 0) : L φ - M φ = 0 := by
  let R : SmoothTest Ω →ₗ[ℝ] ℝ := L-M
  obtain ⟨χ,V,hχ,hχc,hχΩ,hV,hKV,hVΩ,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact (tsupport (φ : Space n → ℝ))
      (Ω : Set (Space n)) φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
  let χt : SmoothTest Ω := ⟨χ,hχ,hχc,hχΩ⟩
  let C := L χt + M χt
  have hC : 0 ≤ C := add_nonneg (hL χt (fun x _ => (hχrange x).1))
    (hM χt (fun x _ => (hχrange x).1))
  by_contra hn
  have hR : 0 < |R φ| := abs_pos.mpr hn
  let ε := |R φ| / (C+1)
  have hε : 0 < ε := div_pos hR (by positivity)
  obtain ⟨β,hβ,hβc,hβΩ,hβrange,hβone,hβsmall,hβzero⟩ :=
    exists_euclidean_pole_cutoffs (Ω : Set (Space n)) Ω.isOpen q hq
  have hcont : Continuous (fun x => |φ x|) := φ.continuous.abs
  have hnhds : {x | |φ x| < ε} ∈ 𝓝 q :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa only [hφq,abs_zero] using hε))
  obtain ⟨k,hk⟩ := (hβsmall {x | |φ x| < ε} hnhds).exists
  let a := smoothTestMul (fun x => 1-β k x) (contDiff_const.sub (hβ k)) φ
  let b := smoothTestMul (β k) (hβ k) φ
  have hA : q ∉ tsupport (a : Space n → ℝ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hβone k] with x hx
    change (1-β k x)*φ x = 0
    rw [hx,sub_self,zero_mul]
  have hZA : R a = 0 := sub_eq_zero.mpr (haway a hA)
  have he : φ = a+b := by
    apply TestFunction.ext
    intro x
    change φ x = (1-β k x)*φ x + β k x*φ x
    ring
  have hRb : R φ = R b := by rw [he,map_add,hZA,zero_add]
  have hb (x : Space n) (hx : x ∈ Ω) : |b x| ≤ ε * χt x := by
    by_cases hφx : x ∈ tsupport (φ : Space n → ℝ)
    · have hχx : χt x = 1 := hχone (hKV hφx)
      rw [hχx,mul_one]
      change |β k x * φ x| ≤ ε
      by_cases hβx : x ∈ tsupport (β k)
      · rw [abs_mul,abs_of_nonneg (hβrange k x).1]
        calc
          β k x * |φ x| ≤ 1 * |φ x| := mul_le_mul_of_nonneg_right (hβrange k x).2 (abs_nonneg _)
          _ ≤ ε := by simpa only [one_mul] using (hk hβx).le
      · rw [image_eq_zero_of_notMem_tsupport hβx,zero_mul,abs_zero]
        exact hε.le
    · have hz := image_eq_zero_of_notMem_tsupport hφx
      change |β k x * φ x| ≤ ε * χ x
      rw [hz,mul_zero,abs_zero]
      exact mul_nonneg hε.le (hχrange x).1
  have hBound : |R b| ≤ C * ε := by
    calc
      |R b| = |L b - M b| := rfl
      _ ≤ |L b| + |M b| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (L b) (-(M b))
      _ ≤ ε * L χt + ε * M χt := add_le_add
        (positive_source_functional_abs_bound L hL b χt ε hb)
        (positive_source_functional_abs_bound M hM b χt ε hb)
      _ = C * ε := by dsimp [C];ring
  rw [← hRb] at hBound
  have heps : ε * (C+1) = |R φ| := div_mul_cancel₀ _ (by positivity)
  nlinarith

 theorem positive_source_residual_eq_mul_value
    (L M : SmoothTest Ω →ₗ[ℝ] ℝ)
    (hL : ∀ φ : SmoothTest Ω, (∀ x ∈ Ω, 0 ≤ φ x) → 0 ≤ L φ)
    (hM : ∀ φ : SmoothTest Ω, (∀ x ∈ Ω, 0 ≤ φ x) → 0 ≤ M φ)
    (q : Space n) (hq : q ∈ Ω)
    (haway : ∀ φ : SmoothTest Ω, q ∉ tsupport (φ : Space n → ℝ) → L φ = M φ)
    (η : SmoothTest Ω) (hηq : η q = 1) (φ : SmoothTest Ω) :
    L φ - M φ = φ q * (L η - M η) := by
  have hz : (φ - φ q • η : SmoothTest Ω) q = 0 := by
    change φ q - φ q * η q = 0
    rw [hηq,mul_one,sub_self]
  have he := positive_source_residual_zero_of_value_zero L M hL hM q hq haway (φ-φ q • η) hz
  simp only [map_sub,map_smul,smul_eq_mul,RingHom.id_apply] at he
  linarith

end WeightedCalderon.GreenSource
end
