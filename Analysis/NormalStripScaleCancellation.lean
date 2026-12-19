module

public import NormalStripRadiusAlgebra

/-! Exact cancellation of the genuine positive constitutive scale in the
normal-strip estimate. All displayed numerical constants are independent
of epsilon, L, amplitude, radius, measured lower set and native state.
This is ordered-field normalization of the previously derived actual
Caccioppoli terms; no PDE or boundary regularity statement is assumed.
Codex AI; attributed real ordered-field calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 18000000

theorem normal_positive_scale_energy_cancel
    (α σ μ g A B C v X : ℝ)
    (hα : 0 < α) (hσ : 0 < σ) (hg : 0 < g)
    (hEnergy : (α*σ)/2*X ≤
      ((A*σ*μ/g)^2+(B*σ*μ/g)^2)*v/(α*σ)+C*σ*μ^2/g^2*v) :
    X ≤ ((2/α)*((A^2+B^2)/α+C))*μ^2/g^2*v := by
  have hh : (α*σ)/2*X ≤
      (α*σ)/2*(((2/α)*((A^2+B^2)/α+C))*μ^2/g^2*v) := by
    calc
      _ ≤ _ := hEnergy
      _ = _ := by field_simp <;> ring
  by_contra hn
  have hx : ((2/α)*((A^2+B^2)/α+C))*μ^2/g^2*v < X := lt_of_not_ge hn
  have hs := mul_lt_mul_of_pos_left hx (show 0 < (α*σ)/2 by positivity)
  linarith only [hh,hs]

theorem normal_source_strip_energy_radius_bound
    (n m α CQ CG CP CR D D1 D2 μ σ g H v X : ℝ)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hα : 0 < α)
    (hCQ : 0 ≤ CQ) (hCG : 0 ≤ CG) (hCP : 0 ≤ CP) (hCR : 0 ≤ CR)
    (hD : 0 ≤ D) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hμ : 0 < μ) (hσ : 0 < σ) (hg : 0 < g)
    (hg1 : g ≤ 1) (hgμ : g ≤ μ) (hH : H ≤ D*μ) (hv : 0 ≤ v)
    (hEnergy : (α*σ)/2*X ≤
      ((n*(CG*σ*μ+2*(CQ*σ*μ)*(D1/g)))^2+
        (m*(CR*σ*(μ+1)+2*(CP*σ*μ)*(D1/g)))^2)*v/(α*σ)+
      2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2)*H*v+
      2*m*H*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g))*v) :
    X ≤ ((2/α)*(
        ((n*(CG+2*CQ*D1))^2+(m*(2*CR+2*CP*D1))^2)/α+
        (2*n*CQ*(D1^2+D2)*D+2*m*D*D1*(2*CR+CP*D1))))*
      μ^2/g^2*v := by
  let A := n*(CG+2*CQ*D1)
  let B := m*(2*CR+2*CP*D1)
  let C := 2*n*CQ*(D1^2+D2)*D+2*m*D*D1*(2*CR+CP*D1)
  obtain ⟨hA,hB⟩ := normal_source_linear_pairing_radius_bounds
    n m CQ CG CP CR D1 μ σ g hn hm hCQ hCG hCP hCR hD1 hμ hσ hg hg1 hgμ
  have hAsq :
      (n*(CG*σ*μ+2*(CQ*σ*μ)*(D1/g)))^2 ≤ (A*σ*μ/g)^2 := by
    have hdiff : 0 ≤
        (A*σ*μ/g-n*(CG*σ*μ+2*(CQ*σ*μ)*(D1/g)))*
        (A*σ*μ/g+n*(CG*σ*μ+2*(CQ*σ*μ)*(D1/g))) :=
      mul_nonneg (sub_nonneg.mpr hA) (by dsimp [A]; positivity)
    nlinarith only [hdiff]
  have hBsq :
      (m*(CR*σ*(μ+1)+2*(CP*σ*μ)*(D1/g)))^2 ≤ (B*σ*μ/g)^2 := by
    have hdiff : 0 ≤
        (B*σ*μ/g-m*(CR*σ*(μ+1)+2*(CP*σ*μ)*(D1/g)))*
        (B*σ*μ/g+m*(CR*σ*(μ+1)+2*(CP*σ*μ)*(D1/g))) :=
      mul_nonneg (sub_nonneg.mpr hB) (by dsimp [B]; positivity)
    nlinarith only [hdiff]
  have hSquares := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hAsq hBsq) hv) (by positivity : 0 ≤ α*σ)
  have hHeight1 := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2) by positivity)
  have hHeight2 := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2*m*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g)) by positivity)
  have hTail :
      2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2)*H+
        2*m*H*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g)) ≤
          C*σ*μ^2/g^2 := by
    calc
      _ ≤ 2*n*(CQ*σ*μ)*((D1/g)^2+D2/g^2)*(D*μ)+
          2*m*(D*μ)*(D1/g)*(CR*σ*(μ+1)+(CP*σ*μ)*(D1/g)) := by
            nlinarith only [hHeight1,hHeight2]
      _ ≤ _ := normal_source_tail_pairing_radius_bound
        n m CQ CP CR D D1 D2 μ σ g hn hm hCQ hCP hCR hD hD1 hD2
        hμ hσ hg hg1 hgμ
  have hTailMeasure := mul_le_mul_of_nonneg_right hTail hv
  have hFinal : (α*σ)/2*X ≤
      ((A*σ*μ/g)^2+(B*σ*μ/g)^2)*v/(α*σ)+C*σ*μ^2/g^2*v := by
    have hh := add_le_add hSquares hTailMeasure
    nlinarith only [hEnergy,hh]
  exact normal_positive_scale_energy_cancel α σ μ g A B C v X hα hσ hg hFinal

end WeightedCalderon.CriticalRegularity
