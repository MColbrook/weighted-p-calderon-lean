module
public import ClosedConvexNonexpansiveRetraction
public import HolderDerivativeComposition
public import Mathlib.Analysis.Calculus.MeanValue

/-! A true scalar jet on a closed convex set gives actual global continuous
bounded scalar/vector extensions. The scalar extension is genuinely Lipschitz
by the mean value theorem for its ACTUAL within-derivative; the jet keeps the
same Holder exponent and constant via a constructed nonexpansive retraction.
We do not assert that the projected vector extension is a global scalar
derivative. Codex AI; Mathlib Hilbert projection,
convex mean value, and Holder norm bounds are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_global_bounded_extensions_of_convex_scalar_jet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Set E) (hClosed : IsClosed K) (hConvex : Convex ℝ K)
    (u : E → ℝ) (J : E → E →L[ℝ] ℝ)
    (P : E) (hPK : P ∈ K) (r M0 : ℝ) (hr : 0 ≤ r)
    (N C a : ℝ≥0)
    (hRadius : ∀ x ∈ K,dist x P ≤ r) (hBase : ‖u P‖ ≤ M0)
    (hJet : ∀ x ∈ K,HasFDerivWithinAt u (J x) K x)
    (hNorm : ∀ x ∈ K,‖J x‖ ≤ N)
    (hHolder : HolderOnWith C a J K) :
    ∃ (uExt : E → ℝ) (JExt : E → E →L[ℝ] ℝ),
      EqOn uExt u K ∧ EqOn JExt J K ∧
      LipschitzWith N uExt ∧ HolderWith C a JExt ∧
      (∀ x,‖uExt x‖ ≤ M0+(N : ℝ)*r) ∧ (∀ x,‖JExt x‖ ≤ N) := by
  classical
  obtain ⟨Q,hQK,hQEq,hQLip⟩ :=
    exists_actual_nonexpansive_retraction_to_closed_convex K ⟨P,hPK⟩ hClosed hConvex
  let uExt := fun x => u (Q x)
  let JExt := fun x => J (Q x)
  have hValueDiff (x y : E) (hx : x ∈ K) (hy : y ∈ K) :
      ‖u x-u y‖ ≤ (N : ℝ)*‖x-y‖ :=
    hConvex.norm_image_sub_le_of_norm_hasFDerivWithin_le hJet hNorm hy hx
  have huLip : LipschitzWith N uExt := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (u (Q x)) (u (Q y)) ≤ (N : ℝ)*dist x y
    rw [dist_eq_norm]
    calc
      ‖u (Q x)-u (Q y)‖ ≤ (N : ℝ)*‖Q x-Q y‖ :=
        hValueDiff (Q x) (Q y) (hQK x) (hQK y)
      _ ≤ (N : ℝ)*dist x y := by
        rw [←dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (by simpa using hQLip.dist_le_mul x y) N.coe_nonneg
  have hJHolder : HolderWith C a JExt := by
    apply holderOnWith_univ.mp
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    calc
      ‖JExt x-JExt y‖ ≤ (C : ℝ)*dist (Q x) (Q y)^(a : ℝ) := by
        simpa only [JExt,dist_eq_norm] using hHolder.dist_le (hQK x) (hQK y)
      _ ≤ (C : ℝ)*dist x y^(a : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        exact Real.rpow_le_rpow (dist_nonneg : 0 ≤ dist (Q x) (Q y))
          (by simpa using hQLip.dist_le_mul x y) a.coe_nonneg
  refine ⟨uExt,JExt,?_,?_,huLip,hJHolder,?_,?_⟩
  · intro x hx
    change u (Q x) = u x
    rw [hQEq hx]
    rfl
  · intro x hx
    change J (Q x) = J x
    rw [hQEq hx]
    rfl
  · intro x
    calc
      ‖uExt x‖ ≤ ‖u (Q x)-u P‖+‖u P‖ := by
        change ‖u (Q x)‖ ≤ _
        simpa only [sub_add_cancel] using norm_add_le (u (Q x)-u P) (u P)
      _ ≤ (N : ℝ)*‖Q x-P‖+M0 :=
        add_le_add (hValueDiff (Q x) P (hQK x) hPK) hBase
      _ ≤ (N : ℝ)*r+M0 := by
        rw [←dist_eq_norm]
        exact add_le_add (mul_le_mul_of_nonneg_left (hRadius (Q x) (hQK x)) N.coe_nonneg) le_rfl
      _ = M0+(N : ℝ)*r := by ring
  · intro x
    exact hNorm (Q x) (hQK x)

end WeightedCalderon.CriticalRegularity
