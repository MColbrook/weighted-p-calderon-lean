module

public import NormalTailYoungAlgebra

/-! Exact intrinsic-radius algebra for the original constitutive scale.
The bounds use ONLY 0<gap<=min(1,mu), not a cap-dependent positive floor.
Displayed raw source constants precede every amplitude, scale and radius.
The genuine sigma factors are retained and both spatial (mu+1) and
cutoff derivative terms are normalized explicitly.
Codex AI; attributed real ordered-field calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem normal_intrinsic_gap_bounds (μ g : ℝ) (hμ : 0 < μ) (hg : 0 < g)
    (hg1 : g ≤ 1) (hgμ : g ≤ μ) :
    μ ≤ μ/g ∧ μ+1 ≤ 2*μ/g := by
  have hμg := mul_le_mul_of_nonneg_left hg1 hμ.le
  constructor
  · apply (le_div_iff₀ hg).2
    linarith only [hμg]
  · apply (le_div_iff₀ hg).2
    nlinarith only [hμg,hgμ]

theorem normal_source_linear_pairing_radius_bounds
    (n m CQ CG CP CR D1 μ σ g : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hCQ : 0 ≤ CQ) (hCG : 0 ≤ CG)
    (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hD1 : 0 ≤ D1)
    (hμ : 0 < μ) (hσ : 0 < σ) (hg : 0 < g) (hg1 : g ≤ 1) (hgμ : g ≤ μ) :
    n*(CG*σ*μ+2*(CQ*σ*μ)*(D1/g)) ≤ (n*(CG+2*CQ*D1))*σ*μ/g ∧
    m*(CR*σ*(μ+1)+2*(CP*σ*μ)*(D1/g)) ≤ (m*(2*CR+2*CP*D1))*σ*μ/g := by
  obtain ⟨hmu,hmu1⟩ := normal_intrinsic_gap_bounds μ g hμ hg hg1 hgμ
  constructor
  · have hbase := mul_le_mul_of_nonneg_left hmu (mul_nonneg hCG hσ.le)
    have hm0 := mul_le_mul_of_nonneg_left hbase hn
    calc
      _=n*(CG*σ*μ)+n*(2*(CQ*σ*μ)*(D1/g)) := by ring
      _ ≤ n*(CG*σ*(μ/g))+n*(2*(CQ*σ*μ)*(D1/g)) := by nlinarith only [hm0]
      _ = _ := by field_simp <;> ring
  · have hbase := mul_le_mul_of_nonneg_left hmu1 (mul_nonneg hCR hσ.le)
    have hm0 := mul_le_mul_of_nonneg_left hbase hm
    calc
      _=m*(CR*σ*(μ+1))+m*(2*(CP*σ*μ)*(D1/g)) := by ring
      _ ≤ m*(CR*σ*(2*μ/g))+m*(2*(CP*σ*μ)*(D1/g)) := by nlinarith only [hm0]
      _ = _ := by field_simp <;> ring

theorem normal_source_tail_pairing_radius_bound
    (n m CQ CP CR D D1 D2 μ σ g : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hCQ : 0 ≤ CQ) (hCP : 0 ≤ CP) (hCR : 0 ≤ CR)
    (hD : 0 ≤ D) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hμ : 0 < μ) (hσ : 0 < σ) (hg : 0 < g) (hg1 : g ≤ 1) (hgμ : g ≤ μ) :
    2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2)*(D*μ)+
      2*m*(D*μ)*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g)) ≤
        (2*n*CQ*(D1^2+D2)*D+2*m*D*D1*(2*CR+CP*D1))*σ*μ^2/g^2 := by
  have hmu1 := (normal_intrinsic_gap_bounds μ g hμ hg hg1 hgμ).2
  have hCR0 := mul_le_mul_of_nonneg_left hmu1 (mul_nonneg hCR hσ.le)
  have hAdd := add_le_add_right hCR0 ((CP*σ*μ)*(D1/g))
  have hFactor : 0 ≤ 2*m*(D*μ)*(D1/g) := by positivity
  have hBound := mul_le_mul_of_nonneg_left hAdd hFactor
  have hBound' :
      2*m*(D*μ)*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g)) ≤
        2*m*(D*μ)*(D1/g)*(CR*σ*(2*μ/g)+(CP*σ*μ)*(D1/g)) := by
    nlinarith only [hBound]
  calc
    _ ≤ 2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2)*(D*μ)+
      2*m*(D*μ)*(D1/g)*(CR*σ*(2*μ/g)+(CP*σ*μ)*(D1/g)) := by
        linarith only [hBound']
    _ = _ := by field_simp <;> ring

end WeightedCalderon.CriticalRegularity
