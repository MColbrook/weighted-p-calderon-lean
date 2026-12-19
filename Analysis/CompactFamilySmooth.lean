module

public import PDE.Analysis.Calculus.CompactCurry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Genuine C-infinity of compactly indexed smooth families in the
supremum norm. The first derivative is reused from immutable PDEAtlas
CompactCurry (Apache-2.0); a constructed bounded interchange map and
finite-order induction derive all higher derivatives, including
operator-valued outputs. No smooth-family certificate is an input.
New extension: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.Parametric

open Set Filter TopologicalSpace BoundedContinuousFunction
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

variable {E F G : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def compactOperatorSwapLinear (K : Compacts F) :
    (K →ᵇ (E →L[ℝ] G)) →ₗ[ℝ] E →ₗ[ℝ] (K →ᵇ G) where
  toFun a :=
    { toFun := fun h =>
        ((ContinuousLinearMap.apply ℝ G h).compLeftContinuousBounded K) a
      map_add' := by
        intro h k
        ext y
        change a y (h+k) = a y h + a y k
        exact map_add (a y) h k
      map_smul' := by
        intro t h
        ext y
        change a y (t • h) = t • a y h
        exact map_smul (a y) t h }
  map_add' := by
    intro a b
    ext h y
    change (a y + b y) h = a y h + b y h
    rfl
  map_smul' := by
    intro t a
    ext h y
    change (t • a y) h = t • a y h
    rfl

theorem compactOperatorSwapLinear_bound (K : Compacts F)
    (a : K →ᵇ (E →L[ℝ] G)) (h : E) :
    ‖compactOperatorSwapLinear K a h‖ ≤ ‖a‖ * ‖h‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg a) (norm_nonneg h))).mpr
  intro y
  change ‖a y h‖ ≤ ‖a‖ * ‖h‖
  exact (a y).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm y) (norm_nonneg h))

def compactOperatorSwap (K : Compacts F) :
    (K →ᵇ (E →L[ℝ] G)) →L[ℝ] E →L[ℝ] (K →ᵇ G) :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        (compactOperatorSwapLinear (E := E) (G := G) K a).mkContinuous ‖a‖
          (compactOperatorSwapLinear_bound K a)
      map_add' := by
        intro a b
        ext h y
        change (a y + b y) h = a y h + b y h
        rfl
      map_smul' := by
        intro t a
        ext h y
        change (t • a y) h = t • a y h
        rfl } 1 (by
      intro a
      simp only [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
        (compactOperatorSwapLinear_bound K a))

theorem compactOperatorSwap_apply
    (K : Compacts F) (a : K →ᵇ (E →L[ℝ] G)) (h : E) (y : K) :
    compactOperatorSwap K a h y = a y h := rfl

theorem compactCurryFDeriv_eq_swap
    (K : Compacts F) (D : E → F → E →L[ℝ] G)
    (hD : Continuous D.uncurry) (x : E) :
    compactCurryFDeriv K D hD x =
      compactOperatorSwap K (compactCurry K D hD x) := by
  ext h y
  rfl

def familyPartialFirst (H : E × F → G) (z : E × F) : E →L[ℝ] G :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E F)

theorem familyPartialFirst_contDiff
    (H : E × F → G) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (familyPartialFirst H) :=
  (hH.fderiv_right (by simp)).clm_comp contDiff_const

theorem familyPartialFirst_hasFDerivAt
    (H : E × F → G) (hH : ContDiff ℝ ∞ H) (x : E) (y : F) :
    HasFDerivAt (fun z => H (z,y)) (familyPartialFirst H (x,y)) x := by
  have hp : HasFDerivAt (fun z : E => (z,y))
      (ContinuousLinearMap.inl ℝ E F) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E F).hasFDerivAt (x := x)).add_const (0,y)
  exact ((hH.differentiable (by simp) (x,y)).hasFDerivAt.comp x hp)

def smoothCompactCurry (H : E × F → G) (hH : ContDiff ℝ ∞ H)
    (K : Compacts F) : E → (K →ᵇ G) :=
  compactCurry K (fun x y => H (x,y)) hH.continuous

theorem smoothCompactCurry_hasFDerivAt
    (H : E × F → G) (hH : ContDiff ℝ ∞ H)
    (K : Compacts F) (x : E) :
    HasFDerivAt (smoothCompactCurry H hH K)
      (compactOperatorSwap K
        (smoothCompactCurry (familyPartialFirst H)
          (familyPartialFirst_contDiff H hH) K x)) x := by
  have h := BoundedContinuousFunction.hasFDerivAt_compactCurry K
    (fun x y => H (x,y)) (fun x y => familyPartialFirst H (x,y))
    hH.continuous (familyPartialFirst_contDiff H hH).continuous
    (familyPartialFirst_hasFDerivAt H hH) x
  rwa [compactCurryFDeriv_eq_swap] at h

theorem smoothCompactCurry_contDiff_nat (k : ℕ) :
    ∀ {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (f : E × F → H) (hf : ContDiff ℝ ∞ f) (K : Compacts F),
      ContDiff ℝ (k : ℕ∞ω) (smoothCompactCurry f hf K) := by
  induction k with
  | zero =>
      intro H _ _ f hf K
      exact contDiff_zero.mpr (BoundedContinuousFunction.continuous_compactCurry
        K (fun x y => f (x,y)) hf.continuous)
  | succ k ih =>
      intro H _ _ f hf K
      have hd : Differentiable ℝ (smoothCompactCurry f hf K) :=
        fun x => (smoothCompactCurry_hasFDerivAt f hf K x).differentiableAt
      have heq : fderiv ℝ (smoothCompactCurry f hf K) =
          fun x => compactOperatorSwap K
            (smoothCompactCurry (familyPartialFirst f)
              (familyPartialFirst_contDiff f hf) K x) :=
        funext fun x => (smoothCompactCurry_hasFDerivAt f hf K x).fderiv
      rw [show ((k+1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω)+1 by simp,contDiff_succ_iff_fderiv]
      refine ⟨hd,by simp,?_⟩
      rw [heq]
      exact (compactOperatorSwap K).contDiff.comp
        (ih (familyPartialFirst f) (familyPartialFirst_contDiff f hf) K)

theorem smoothCompactCurry_contDiff
    (H : E × F → G) (hH : ContDiff ℝ ∞ H) (K : Compacts F) :
    ContDiff ℝ ∞ (smoothCompactCurry H hH K) := by
  rw [contDiff_infty]
  intro k
  exact smoothCompactCurry_contDiff_nat k H hH K

end WeightedCalderon.Parametric
end
