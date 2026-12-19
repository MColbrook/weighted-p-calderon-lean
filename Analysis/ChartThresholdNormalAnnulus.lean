module

public import ChartNormalAnnulus

/-! Actual two-state annulus at ANY fixed positive component threshold.
The previous compact chart bounds give the true lower band a*mu,
with theta=a/(B*K0) chosen before amplitudes/states. No attained
annulus certificate is assumed. Extends the checked half-threshold
construction, Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_chart_threshold_normal_annulus {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (C a : ℝ) (hC : 0≤C) (ha : 0<a) (ha1 : a≤1) :
    ∃ K0 θ : ℝ,0<K0 ∧ 0<θ ∧ θ≤1 ∧
      ∀ μ : ℝ,0<μ → ∀ P : EuclideanSpace ℝ (Fin n),∀ y∈K,∀ v r : EuclideanSpace ℝ (Fin n),∀ k : Fin n,
      (∀ i : Fin n,|v i|≤μ) →
      (∀ i : Fin n,|r i|≤μ+C*dist y P) →
      dist y P≤μ →
      a*μ≤|v k| → r k=v k →
      θ*(K0*μ)≤‖chartGradientMap E y v‖ ∧ ‖chartGradientMap E y v‖≤K0*μ ∧
      θ*(K0*μ)≤‖chartGradientMap E y r‖ ∧ ‖chartGradientMap E y r‖≤K0*μ := by
  obtain ⟨B,D,hB,hD,hgeom⟩ := exists_actual_compact_chart_gradient_two_sided E hE hEi K hK hKt
  let K0 : ℝ := max (D*Real.sqrt (n : ℝ)*(1+C)) 1
  have hK0 : 0<K0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBpos : 0<B := lt_of_lt_of_le one_pos hB
  have hDpos : 0<D := lt_of_lt_of_le one_pos hD
  have hden : 0<B*K0 := by positivity
  have hden1 : 1≤B*K0 := by
    have hh : 1≤B*K0 := by
      simpa only [one_mul] using mul_le_mul hB (show 1≤K0 from le_max_right _ _) zero_le_one hBpos.le
    linarith
  refine ⟨K0,a/(B*K0),hK0,div_pos ha hden,(div_le_one₀ hden).2 (ha1.trans hden1),?_⟩
  intro μ hμ P y hy v r k hv hr hdist hk hrk
  have hnv := euclidean_norm_le_sqrt_card_mul_of_component_bound v μ hμ.le hv
  have hnr := euclidean_norm_le_sqrt_card_mul_of_component_bound r
    (μ+C*dist y P) (by positivity) hr
  have hdata : μ+C*dist y P≤(1+C)*μ := by
    nlinarith only [mul_le_mul_of_nonneg_left hdist hC]
  have hhigh (z : EuclideanSpace ℝ (Fin n))
      (hz : ‖z‖≤Real.sqrt (n : ℝ)*((1+C)*μ)) :
      ‖chartGradientMap E y z‖≤K0*μ := by
    calc
      _ ≤ D*‖z‖ := (hgeom y hy z).2
      _ ≤ D*(Real.sqrt (n : ℝ)*((1+C)*μ)) := mul_le_mul_of_nonneg_left hz hDpos.le
      _ = (D*Real.sqrt (n : ℝ)*(1+C))*μ := by ring
      _ ≤ K0*μ := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le
  have hlow (z : EuclideanSpace ℝ (Fin n)) (hz : a*μ≤|z k|) :
      a/(B*K0)*(K0*μ)≤‖chartGradientMap E y z‖ := by
    have hc : |z k|≤‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k
    have hh : a*μ≤B*‖chartGradientMap E y z‖ := hz.trans (hc.trans (hgeom y hy z).1)
    have hdiv : a*μ/B≤‖chartGradientMap E y z‖ := by
      apply (div_le_iff₀ (by positivity : 0<B)).2
      nlinarith only [hh]
    have heq : a/(B*K0)*(K0*μ)=a*μ/B := by
      field_simp [hK0.ne',hBpos.ne']
    exact heq.trans_le hdiv
  refine ⟨hlow v hk,hhigh v (hnv.trans ?_),hlow r ?_,hhigh r (hnr.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith : μ≤(1+C)*μ) (Real.sqrt_nonneg _)
  · simpa only [hrk] using hk
  · exact mul_le_mul_of_nonneg_left hdata (Real.sqrt_nonneg _)

end WeightedCalderon.CriticalRegularity
