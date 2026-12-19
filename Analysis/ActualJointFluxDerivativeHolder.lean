module
public import ActualZeroPreservingBoundedDerivativeExtension
public import BoundedHolderOperations
public import PDE.Elliptic.Regularity.Interior.Schauder.HigherOrder.HolderCalculus
/-! Derived Holder control of the genuine joint flux derivative on a compact
attained range. Smooth extension and actual compact Holder composition produce
the bound; no coefficient or forcing Holder certificate is assumed.
The position/gradient joint field and unit-direction coordinate evaluations
are handled by genuine product/operator norms. PDEAtlas Apache-2.0 and
Mathlib/project Holder calculus reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric PDE.Elliptic.Regularity.Schauder
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem exists_actual_joint_position_holder_on_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsCompact S) (hConv : Convex ℝ S)
    (Z : E → F) (C β : ℝ≥0) (hβ1 : β≤1) (hZ : HolderOnWith C β Z S) :
    ∃ K : ℝ≥0,HolderOnWith K β (fun x => (x,Z x)) S := by
  obtain ⟨CI,hId⟩ := exists_holderOnWith_of_contDiffOn hS hConv
    (show ContDiffOn ℝ 1 (fun x : E => x) S from contDiff_id.contDiffOn) hβ1
  refine ⟨CI+C,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  change max ‖x-y‖ ‖Z x-Z y‖ ≤ _
  have hPow : 0≤dist x y^(β : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hIx : ‖x-y‖≤(CI : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hId.dist_le hx hy
  have hZx : ‖Z x-Z y‖≤(C : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hZ.dist_le hx hy
  exact max_le
    (hIx.trans (mul_le_mul_of_nonneg_right (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_right C.coe_nonneg) hPow))
    (hZx.trans (mul_le_mul_of_nonneg_right (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_left CI.coe_nonneg) hPow))

theorem exists_actual_joint_flux_derivative_holder_on_compact_range
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E → F) {O : Set E} (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0=0)
    {S : Set X} (hS : IsCompact S) (Z : X → E)
    (C β : ℝ≥0) (hβ : 0<β) (hZ : HolderOnWith C β Z S)
    (hZO : ∀ x ∈ S,Z x ∈ O) :
    ∃ K : ℝ≥0,HolderOnWith K β (fun x => fderiv ℝ B (Z x)) S := by
  have hZc : ContinuousOn Z S := hZ.continuousOn hβ
  have hK : IsCompact (Z '' S) := hS.image_of_continuousOn hZc
  have hKO : Z '' S ⊆ O := by rintro z ⟨x,hx,rfl⟩; exact hZO x hx
  obtain ⟨Φ,L,V,hΦ,hΦc,hZero,hLip,hBound,hV,hKV,hVO,hEq,hD⟩ :=
    exists_actual_zero_preserving_bounded_derivative_extension hO hK hKO hB hB0
  have hDΦ : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  obtain ⟨K,hKHolder⟩ := exists_holderOnWith_comp_of_contDiff hS hZc hZ
    (hDΦ.of_le (by simp))
  refine ⟨K,?_⟩
  intro x hx y hy
  change edist (fderiv ℝ B (Z x)) (fderiv ℝ B (Z y)) ≤ _
  rw [← hD (hKV (mem_image_of_mem Z hx)),← hD (hKV (mem_image_of_mem Z hy))]
  exact hKHolder x hx y hy

theorem actual_joint_derivative_unit_coordinate_holder {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {S : Set X} (D : X → (E →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (C β : ℝ≥0) (hD : HolderOnWith C β D S)
    (v : E) (hv : ‖v‖≤1) (i : Fin n) :
    HolderOnWith C β (fun x => D x v i) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hDist : ‖D x-D y‖≤(C : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hD.dist_le hx hy
  calc
    _ = ‖((D x-D y) v) i‖ := rfl
    _ ≤ ‖(D x-D y) v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖D x-D y‖*‖v‖ := (D x-D y).le_opNorm v
    _ ≤ ((C : ℝ)*dist x y^(β : ℝ))*1 :=
      mul_le_mul hDist hv (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

end WeightedCalderon.CriticalRegularity
