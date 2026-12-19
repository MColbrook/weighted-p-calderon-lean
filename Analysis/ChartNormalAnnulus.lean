module

public import NativeReferenceLocalBand
public import ChartGradientRange

/-! A genuine attained annulus from local component bounds.
Compact actual chart/inverse derivatives construct two-sided gradient
bounds. A shared full normal component above half the local component
amplitude then places BOTH the main and same reference physical gradients
in ONE constitutive annulus. Its constants precede every amplitude and
state; sqrt(n), datum variation and inverse geometry are retained.
No physical annulus or numerical singular-value certificate is assumed.
Reuse attributed inverse-germ/compact-derivative proofs and genuine
Euclidean coordinate norm estimates. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_compact_chart_gradient_two_sided {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target) :
    ∃ B D : ℝ,1≤B ∧ 1≤D ∧ ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),
      ‖z‖≤B*‖chartGradientMap E y z‖ ∧ ‖chartGradientMap E y z‖≤D*‖z‖ := by
  obtain ⟨B,hB,hRange⟩ := exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  obtain ⟨J0,J1,D,κ,hJ0,hJ1,hD,hκ,hgeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  refine ⟨max B 1,max D 1,le_max_right _ _,le_max_right _ _,?_⟩
  intro y hy z
  constructor
  · exact (hRange y hy z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hM : ‖chartGradientMap E y‖≤D := by
      change ‖(fderiv ℝ (fun x => E x) (E.symm y)).adjoint‖≤D
      rw [LinearIsometryEquiv.norm_map]
      exact (hgeom y hy).2.2.1
    exact (ContinuousLinearMap.le_opNorm _ z).trans
      (mul_le_mul_of_nonneg_right (hM.trans (le_max_left _ _)) (norm_nonneg _))

theorem exists_actual_chart_full_normal_annulus {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (C : ℝ) (hC : 0≤C) :
    ∃ K0 θ : ℝ,0<K0 ∧ 0<θ ∧ θ≤1 ∧
      ∀ μ : ℝ,0<μ → ∀ P : EuclideanSpace ℝ (Fin n),∀ y∈K,∀ v r : EuclideanSpace ℝ (Fin n),∀ k : Fin n,
      (∀ i : Fin n,|v i|≤μ) →
      (∀ i : Fin n,|r i|≤μ+C*dist y P) →
      dist y P≤μ →
      μ/2≤|v k| → r k=v k →
      θ*(K0*μ)≤‖chartGradientMap E y v‖ ∧ ‖chartGradientMap E y v‖≤K0*μ ∧
      θ*(K0*μ)≤‖chartGradientMap E y r‖ ∧ ‖chartGradientMap E y r‖≤K0*μ := by
  obtain ⟨B,D,hB,hD,hgeom⟩ := exists_actual_compact_chart_gradient_two_sided E hE hEi K hK hKt
  let K0 : ℝ := max (D*Real.sqrt (n : ℝ)*(1+C)) 1
  have hK0 : 0<K0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBpos : 0<B := lt_of_lt_of_le one_pos hB
  have hDpos : 0<D := lt_of_lt_of_le one_pos hD
  have hden : 0<2*B*K0 := by positivity
  have hden1 : 1≤2*B*K0 := by
    have hh : 1≤B*K0 := by
      simpa only [one_mul] using mul_le_mul hB (show 1≤K0 from le_max_right _ _) zero_le_one hBpos.le
    linarith
  refine ⟨K0,1/(2*B*K0),hK0,div_pos one_pos hden,(div_le_one₀ hden).2 hden1,?_⟩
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
  have hlow (z : EuclideanSpace ℝ (Fin n)) (hz : μ/2≤|z k|) :
      1/(2*B*K0)*(K0*μ)≤‖chartGradientMap E y z‖ := by
    have hc : |z k|≤‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k
    have hh : μ/2≤B*‖chartGradientMap E y z‖ := hz.trans (hc.trans (hgeom y hy z).1)
    have hdiv : μ/(2*B)≤‖chartGradientMap E y z‖ := by
      apply (div_le_iff₀ (by positivity : 0<2*B)).2
      nlinarith only [hh]
    have heq : 1/(2*B*K0)*(K0*μ)=μ/(2*B) := by
      field_simp
    exact heq.trans_le hdiv
  refine ⟨hlow v hk,hhigh v (hnv.trans ?_),hlow r ?_,hhigh r (hnr.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith : μ≤(1+C)*μ) (Real.sqrt_nonneg _)
  · simpa only [hrk] using hk
  · exact mul_le_mul_of_nonneg_left hdata (Real.sqrt_nonneg _)

end WeightedCalderon.CriticalRegularity
