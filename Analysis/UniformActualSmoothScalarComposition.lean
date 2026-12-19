module
public import HolderScalarAnchorBounds
public import CompactSmoothMapBounds
public import HolderDerivativeComposition

/-! True smooth changes of coordinates preserve actual scalar C1 and local
same-exponent derivative Holder bounds, with value/derivative bounds uniform
over EVERY scalar satisfying fixed genuine anchor data. Compact smooth map
realizations construct the map budgets before unknown scalars.
Codex AI; attributed actual mean-value, compact-map,
and Frechet chain/Holder proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_actual_smooth_scalar_composition_bounds
    {n k : ℕ}
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (hE : ContDiff ℝ ∞ E)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (P : EuclideanSpace ℝ (Fin k)) (r : ℝ) (hr : 0 ≤ r)
    (hImage : MapsTo E K (closedBall P r))
    (M0 N C a : ℝ≥0) (ha1 : a ≤ 1) :
    ∃ Mf Mfd Cf : ℝ≥0,
      ∀ u : EuclideanSpace ℝ (Fin k) → ℝ,
        ContDiff ℝ 1 u → ‖u P‖ ≤ M0 → ‖fderiv ℝ u P‖ ≤ N →
        HolderWith C a (fderiv ℝ u) →
        ContDiff ℝ 1 (u ∘ E) ∧
        (∀ x ∈ K,‖(u ∘ E) x‖ ≤ Mf) ∧
        (∀ x ∈ K,‖fderiv ℝ (u ∘ E) x‖ ≤ Mfd) ∧
        HolderOnWith Cf a (fderiv ℝ (u ∘ E)) K := by
  classical
  obtain ⟨F,V,L,Ld,B,hF,hFc,hV,hKV,hGerm,hL,hLd,hB,hFLip,hFDLip,hFNorm⟩ :=
    exists_actual_compact_smooth_map_near_compact E hE K hK
  have hEq (x) (hx : x ∈ K) : F x = E x := (hGerm x (hKV hx)).self_of_nhds
  have hDEq (x) (hx : x ∈ K) : fderiv ℝ F x = fderiv ℝ E x :=
    ((hGerm x (hKV hx)).fderiv (𝕜 := ℝ)).self_of_nhds
  have hENorm (x) (hx : x ∈ K) : ‖fderiv ℝ E x‖ ≤ B := by
    rw [←hDEq x hx]
    exact hFNorm x
  have hELip : LipschitzOnWith L E K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [←hEq x hx,←hEq y hy]
    exact hFLip.dist_le_mul x y
  have hFDHolder := holderWith_of_bounded_lipschitz
    (fderiv ℝ F) Ld B a ha1 hFDLip hFNorm
  have hDEHolder : HolderOnWith (Ld+2*B) a (fderiv ℝ E) K := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    rw [←hDEq x hx,←hDEq y hy]
    simpa only [dist_eq_norm] using hFDHolder.dist_le x y
  let Mu : ℝ≥0 := ⟨(N : ℝ)+(C : ℝ)*r^(a : ℝ),by positivity⟩
  let Mf : ℝ≥0 := ⟨(M0 : ℝ)+(Mu : ℝ)*r,by positivity⟩
  let Mfd : ℝ≥0 := Mu*B
  let Cf : ℝ≥0 := (C*L^(a : ℝ))*B+Mu*(Ld+2*B)
  refine ⟨Mf,Mfd,Cf,?_⟩
  intro u hu huP hDuP huHolder
  obtain ⟨hDuBound,huBound⟩ :=
    actual_C1_holder_anchor_ball_bounds u hu P r hr M0 N C a huP hDuP huHolder
  have hDu : ∀ x ∈ K,DifferentiableAt ℝ u (E x) :=
    fun x _ => hu.differentiable (by norm_num) (E x)
  have hDE : ∀ x ∈ K,DifferentiableAt ℝ E x :=
    fun x _ => hE.differentiable (by simp) x
  have hMu : ∀ x ∈ K,‖fderiv ℝ u (E x)‖ ≤ Mu := by
    intro x hx
    exact hDuBound (E x) (hImage hx)
  refine ⟨hu.comp (hE.of_le (by simp)),?_,?_,
    holderOnWith_fderiv_comp_of_actual_bounds C (Ld+2*B) Mu B L a
      u E K hDu hDE (huHolder.holderOnWith (E '' K)) hDEHolder hELip hMu hENorm⟩
  · intro x hx
    exact huBound (E x) (hImage hx)
  · intro x hx
    rw [((hDu x hx).hasFDerivAt.comp x (hDE x hx).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hMu x hx) (hENorm x hx) (norm_nonneg _) Mu.coe_nonneg)

end WeightedCalderon.CriticalRegularity
