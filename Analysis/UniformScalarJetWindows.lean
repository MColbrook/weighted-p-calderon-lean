module
public import UniformHolderEquicontinuity
public import HolderScalarAnchorBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! A genuine global C1 scalar sequence with common derivative norm/Holder
bounds and a common anchor bound has a true uniformly convergent subsequence
of its PAIRED scalar and actual Riesz gradient on a compact ball. Scalar
boundedness/equicontinuity are derived from the actual mean value theorem;
gradient equicontinuity is derived from the actual Frechet Holder bound.
Mathlib Arzela-Ascoli is applied to the REAL scalar/vector pair, so both limits
come from the same subsequence. No convergence or equicontinuity is assumed.
Codex AI; attributed Mathlib Riesz, MVT, Holder and
Arzela-Ascoli proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_scalar_gradient_pair_subsequence
    {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 ≤ R)
    (M0 B C a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ j,ContDiff ℝ 1 (u j))
    (hAnchor : ∀ j,‖u j P‖ ≤ M0)
    (hDNorm : ∀ j x,‖fderiv ℝ (u j) x‖ ≤ B)
    (hHolder : ∀ j,HolderWith C a (fderiv ℝ (u j))) :
    ∃ F : ℕ → closedBall P R →ᵇ (ℝ × EuclideanSpace ℝ (Fin n)),
      (∀ j x,F j x = (u j x,gradient (u j) x)) ∧
      ∃ (H : closedBall P R →ᵇ (ℝ × EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (F ∘ φ) atTop (nhds H) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K := closedBall P R
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall P R)
  let M : ℝ≥0 := ⟨(M0 : ℝ)+(B : ℝ)*R,by positivity⟩
  have hLip (j) : LipschitzWith B (u j) :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := u j)
      ((hu j).differentiable (by norm_num))
      (fun x => by exact_mod_cast hDNorm j x)
  have hValueBound (j) (x : K) : ‖u j x‖ ≤ M := by
    have hd : dist (u j x) (u j P) ≤ (B : ℝ)*dist (x : E) P :=
      (hLip j).dist_le_mul x P
    change ‖u j x‖ ≤ (M0 : ℝ)+(B : ℝ)*R
    calc
      ‖u j x‖ ≤ ‖u j x-u j P‖+‖u j P‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u j x-u j P) (u j P)
      _ ≤ (B : ℝ)*dist (x : E) P+(M0 : ℝ) :=
        add_le_add (by simpa only [dist_eq_norm] using hd) (hAnchor j)
      _ ≤ (B : ℝ)*R+(M0 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left x.property B.coe_nonneg) le_rfl
      _ = _ := by ring
  have hGradNorm (j) (x : E) : ‖gradient (u j) x‖ ≤ B := by
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u j) x)‖ ≤ B
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact hDNorm j x
  have hGradCont (j) : Continuous (gradient (u j)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hu j).continuous_fderiv (by norm_num))
  let F (j : ℕ) : K →ᵇ (ℝ × E) := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (u j x,gradient (u j) x),
      (((hu j).continuous.comp continuous_subtype_val).prodMk
        ((hGradCont j).comp continuous_subtype_val))⟩
  have hPairHolder (j) : HolderWith (B+2*M+C) a (F j) := by
    have hLipK : LipschitzWith B (fun x : K => u j x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (u j x) (u j y) ≤ (B : ℝ)*dist (x : E) (y : E)
      exact (hLip j).dist_le_mul x y
    have hScalarH := holderWith_of_bounded_lipschitz
      (fun x : K => u j x) B M a ha1 hLipK (hValueBound j)
    apply holderOnWith_univ.mp
    apply actual_holderOnWith_of_norm_distance_bound
    intro x _hx y _hy
    have hScalar : ‖u j x-u j y‖ ≤ ((B+2*M : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
      simpa only [dist_eq_norm] using hScalarH.dist_le x y
    have hGrad : ‖gradient (u j) x-gradient (u j) y‖ ≤
        (C : ℝ)*dist x y^(a : ℝ) := by
      change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u j) x)-
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u j) y)‖ ≤ _
      rw [←map_sub,(InnerProductSpace.toDual ℝ E).symm.norm_map]
      change ‖fderiv ℝ (u j) x-fderiv ℝ (u j) y‖ ≤
        (C : ℝ)*dist (x : E) (y : E)^(a : ℝ)
      simpa only [dist_eq_norm] using (hHolder j).dist_le (x : E) (y : E)
    have hPow : 0 ≤ dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
    change max ‖u j x-u j y‖ ‖gradient (u j) x-gradient (u j) y‖ ≤ _
    apply max_le
    · exact hScalar.trans (mul_le_mul_of_nonneg_right
        (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_right C.coe_nonneg) hPow)
    · exact hGrad.trans (mul_le_mul_of_nonneg_right
        (by
          simp only [NNReal.coe_add]
          exact le_add_of_nonneg_left (show 0 ≤ ((B+2*M : ℝ≥0) : ℝ) from NNReal.coe_nonneg _))
        hPow)
  have hEqui : Equicontinuous (fun j x => F j x) :=
    actual_equicontinuous_of_uniform_holder (fun j (x : K) => F j x)
      (B+2*M+C) a ha (fun j => hPairHolder j)
  have hBound (j) (x : K) : ‖F j x‖ ≤ max (M : ℝ) (B : ℝ) := by
    change max ‖u j x‖ ‖gradient (u j) x‖ ≤ max (M : ℝ) (B : ℝ)
    exact max_le_max (hValueBound j x) (hGradNorm j x)
  obtain ⟨H,φ,hφ,hConv⟩ := exists_actual_uniform_bounded_subsequence_on_compact
    F hEqui (max (M : ℝ) (B : ℝ)) hBound
  exact ⟨F,(fun _ _ => rfl),H,φ,hφ,hConv⟩

end WeightedCalderon.CriticalRegularity
