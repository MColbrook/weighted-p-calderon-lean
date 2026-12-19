module
public import BoundedHolderOperations
public import PDE.Analysis.Normed.PiLp.CompareExp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! ACTUAL all-finite-order top-jet Holder assembly for finite scalar
coordinates and products. Every coordinate jet is the true iterated Frechet
derivative, identified by the genuine continuous-linear postcomposition
identity. The Euclidean norm is bounded by the finite sum of coordinate
norms; the product norm is the maximum. The resulting constants are
explicit SUMS, with no compactness, convexity, positive exponent, or
proposed tensor derivative certificate. Order zero and zero coordinates
are included. Codex AI; attributed Mathlib actual
CLM derivative identity and true multilinear operator norm, pinned PDEAtlas
PiLp finite norm bound and project actual Holder constructor, are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_iteratedFDeriv_postcompose_clm_eval
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (L : F →L[ℝ] G) (f : E → F) (hf : ContDiff ℝ k f)
    (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (L ∘ f) x v = L (iteratedFDeriv ℝ k f x v) := by
  rw [L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

theorem actual_iteratedFDeriv_finite_coordinate_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (k : ℕ) (g : E → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ k g)
    (x : E) (v : Fin k → E) (i : Fin n) :
    iteratedFDeriv ℝ k (fun x => g x i) x v=(iteratedFDeriv ℝ k g x v) i := by
  exact actual_iteratedFDeriv_postcompose_clm_eval
    k (EuclideanSpace.proj i) g hg x v

theorem actual_holder_iteratedFDeriv_finite_coordinate_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (k : ℕ) (K : Set E) (g : E → EuclideanSpace ℝ (Fin n))
    (hg : ContDiff ℝ k g) (C : Fin n → ℝ≥0) (a : ℝ≥0)
    (hCoordinates : ∀ i,HolderOnWith (C i) a
      (iteratedFDeriv ℝ k (fun x => g x i)) K) :
    HolderOnWith (∑ i,C i) a (iteratedFDeriv ℝ k g) K := by
  classical
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _))
  intro v
  calc
    ‖(iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y) v‖ ≤
        ∑ i : Fin n,‖((iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y) v) i‖ :=
      PiLp.norm_le_sum_norm _
    _ ≤ ∑ i : Fin n,((C i : ℝ)*dist x y^(a : ℝ))*(∏ j,‖v j‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hxy : ‖iteratedFDeriv ℝ k (fun x => g x i) x-
          iteratedFDeriv ℝ k (fun x => g x i) y‖ ≤ (C i : ℝ)*dist x y^(a : ℝ) := by
        simpa only [dist_eq_norm] using (hCoordinates i).dist_le hx hy
      have hEval : ((iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y) v) i=
          (iteratedFDeriv ℝ k (fun x => g x i) x-
            iteratedFDeriv ℝ k (fun x => g x i) y) v := by
        simp only [ContinuousMultilinearMap.sub_apply,PiLp.sub_apply,
          actual_iteratedFDeriv_finite_coordinate_eval k g hg]
      rw [hEval]
      exact ((iteratedFDeriv ℝ k (fun x => g x i) x-
        iteratedFDeriv ℝ k (fun x => g x i) y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hxy (by positivity))
    _ = _ := by
      simp only [NNReal.coe_sum,Finset.sum_mul]

theorem actual_finite_scalar_coordinate_Ck_holder_assembly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (k : ℕ) (K : Set E) (f : Fin n → E → ℝ)
    (hf : ∀ i,ContDiff ℝ k (f i)) (C : Fin n → ℝ≥0) (a : ℝ≥0)
    (hCoordinates : ∀ i,HolderOnWith (C i) a (iteratedFDeriv ℝ k (f i)) K) :
    ContDiff ℝ k (fun x => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n))) ∧
      HolderOnWith (∑ i,C i) a (iteratedFDeriv ℝ k
        (fun x => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ (Fin n)))) K := by
  let g : E → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (fun i => f i x)
  have hg : ContDiff ℝ k g := (contDiff_piLp (p := 2)).mpr hf
  exact ⟨hg,actual_holder_iteratedFDeriv_finite_coordinate_map k K g hg C a hCoordinates⟩

theorem actual_holder_iteratedFDeriv_product
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (K : Set E) (f : E → F) (g : E → G)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (Cf Cg a : ℝ≥0)
    (hF : HolderOnWith Cf a (iteratedFDeriv ℝ k f) K)
    (hG : HolderOnWith Cg a (iteratedFDeriv ℝ k g) K) :
    HolderOnWith (Cf+Cg) a (iteratedFDeriv ℝ k (fun x => (f x,g x))) K := by
  let p : E → F × G := fun x => (f x,g x)
  have hp : ContDiff ℝ k p := hf.prodMk hg
  have hFRead (x : E) (v : Fin k → E) :
      (iteratedFDeriv ℝ k p x v).1=iteratedFDeriv ℝ k f x v :=
    (actual_iteratedFDeriv_postcompose_clm_eval
      k (ContinuousLinearMap.fst ℝ F G) p hp x v).symm
  have hGRead (x : E) (v : Fin k → E) :
      (iteratedFDeriv ℝ k p x v).2=iteratedFDeriv ℝ k g x v :=
    (actual_iteratedFDeriv_postcompose_clm_eval
      k (ContinuousLinearMap.snd ℝ F G) p hp x v).symm
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _))
  intro v
  have hFC : ‖iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y‖≤
      (Cf : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hF.dist_le hx hy
  have hGC : ‖iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y‖≤
      (Cg : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hG.dist_le hx hy
  have hProd : 0≤∏ j,‖v j‖ := by positivity
  have hDist : 0≤dist x y^(a : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hFCoe : (Cf : ℝ)≤((Cf+Cg : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add];exact le_add_of_nonneg_right Cg.coe_nonneg
  have hGCoe : (Cg : ℝ)≤((Cf+Cg : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add];exact le_add_of_nonneg_left Cf.coe_nonneg
  change ‖(iteratedFDeriv ℝ k p x-iteratedFDeriv ℝ k p y) v‖≤_
  rw [Prod.norm_def]
  apply max_le
  · have hEval : ((iteratedFDeriv ℝ k p x-iteratedFDeriv ℝ k p y) v).1=
        (iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y) v := by
      simp only [ContinuousMultilinearMap.sub_apply,Prod.fst_sub,hFRead]
    rw [hEval]
    exact ((iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hFC hProd).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hFCoe hDist) hProd))
  · have hEval : ((iteratedFDeriv ℝ k p x-iteratedFDeriv ℝ k p y) v).2=
        (iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y) v := by
      simp only [ContinuousMultilinearMap.sub_apply,Prod.snd_sub,hGRead]
    rw [hEval]
    exact ((iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hGC hProd).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hGCoe hDist) hProd))

end WeightedCalderon.CriticalRegularity
