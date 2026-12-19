module
public import NativeNormalShearFrozenEllipticity
public import NativeNormalShearUniformRadial
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! A CANONICAL normalizing shear varies continuously with a genuine continuous
SPD frozen matrix family. Compactness constructs ONE set of positive ellipticity,
entry, radius and radial-weight bounds BEFORE every centre. No uniform shear
or ellipticity certificate is assumed. Actual shear maps and literal matrices
are used. Attribution: Mathlib finite-dimensional operator topology, compact
extrema and positive matrix forms, and the attributed project compact positive
matrix theorem/PDEAtlas coordinates. New proofs: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeFrozenNormalizingShear
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => -B i.castSucc (Fin.last m) / B (Fin.last m) (Fin.last m))

private theorem normal_diag_pos
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hB : B.PosDef) :
    0 < B (Fin.last m) (Fin.last m) := by
  have h := hB.dotProduct_mulVec_pos
    (x := Pi.single (Fin.last m) (1 : ℝ)) (by simp)
  simpa [dotProduct,Matrix.mulVec,Pi.single_apply] using h

theorem nativeFrozenNormalizingShear_cross
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hB : B.PosDef) :
    ∀ i : Fin m,
      nativeNormalShearCongruence (nativeFrozenNormalizingShear B) B
          i.castSucc (Fin.last m) = 0 ∧
      nativeNormalShearCongruence (nativeFrozenNormalizingShear B) B
          (Fin.last m) i.castSucc = 0 := by
  have hs (i j : Fin (m+1)) : B i j = B j i := by
    have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j)
      hB.isHermitian
    simpa only [Matrix.conjTranspose_apply,star_trivial] using h.symm
  have hn := (normal_diag_pos B hB).ne'
  have hr (i : Fin m) :
      nativeNormalShearCongruence (nativeFrozenNormalizingShear B) B
          i.castSucc (Fin.last m) = 0 := by
    rw [nativeNormalShearCongruence_tangent_normal]
    change B i.castSucc (Fin.last m) +
      (-B i.castSucc (Fin.last m) / B (Fin.last m) (Fin.last m)) *
        B (Fin.last m) (Fin.last m) = 0
    field_simp [hn]
    <;> ring
  intro i
  exact ⟨hr i,(nativeNormalShearCongruence_symm _ B hs _ _).trans (hr i)⟩

theorem nativeFrozenNormalizingShear_continuousOn
    {X : Type*} [TopologicalSpace X] (K : Set X)
    (B : X → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : ContinuousOn B K)
    (hn : ∀ x ∈ K,B x (Fin.last m) (Fin.last m) ≠ 0) :
    ContinuousOn (fun x => nativeFrozenNormalizingShear (B x)) K := by
  change ContinuousOn (fun x => WithLp.toLp 2
    (fun i : Fin m => -B x i.castSucc (Fin.last m) /
      B x (Fin.last m) (Fin.last m))) K
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have hi : ContinuousOn (fun x => B x i.castSucc (Fin.last m)) K :=
    (continuous_apply (Fin.last m)).comp_continuousOn
      ((continuous_apply i.castSucc).comp_continuousOn hB)
  have hh : ContinuousOn (fun x => B x (Fin.last m) (Fin.last m)) K :=
    (continuous_apply (Fin.last m)).comp_continuousOn
      ((continuous_apply (Fin.last m)).comp_continuousOn hB)
  exact hi.neg.div hh hn

theorem nativeNormalPointShear_clm_continuous :
    Continuous (fun v : EuclideanSpace ℝ (Fin m) =>
      (nativeNormalPointShear v).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro x
  change Continuous (fun v : EuclideanSpace ℝ (Fin m) =>
    WithLp.toLp 2 (fun i : Fin (m+1) => nativeNormalPointShear v x i))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (m+1) => ℝ)).comp
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last =>
      simp only [nativeNormalPointShear_height]
      exact continuous_const
  | cast i =>
      simp only [nativeNormalPointShear_castSucc]
      exact continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i))

theorem nativeNormalShearRadiusFactor_continuous :
    Continuous (nativeNormalShearRadiusFactor (m := m)) :=
  nativeNormalPointShear_clm_continuous.norm.max continuous_const

theorem nativeNormalShearMatrix_continuous :
    Continuous (nativeNormalShearMatrix (m := m)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) i).comp
    (nativeNormalPointShear_clm_continuous.clm_apply continuous_const)

theorem nativeNormalShearCongruence_continuousOn
    {X : Type*} [TopologicalSpace X] (K : Set X)
    (v : X → EuclideanSpace ℝ (Fin m))
    (B : X → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hv : ContinuousOn v K) (hB : ContinuousOn B K) :
    ContinuousOn (fun x => nativeNormalShearCongruence (v x) (B x)) K := by
  have hM (i j : Fin (m+1)) :
      ContinuousOn (fun x => nativeNormalShearMatrix (-v x) i j) K :=
    (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn
        (nativeNormalShearMatrix_continuous.comp_continuousOn hv.neg))
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact continuousOn_finset_sum _ (fun k _ =>
    continuousOn_finset_sum _ (fun l _ =>
      ((hM i k).mul (hM j l)).mul
        ((continuous_apply l).comp_continuousOn
          ((continuous_apply k).comp_continuousOn hB))))

theorem nativeNormalShearTotalWeight_continuous :
    Continuous (fun v : EuclideanSpace ℝ (Fin m) =>
      ∑ i : Fin (m+1), ∑ j : Fin (m+1), nativeShearCoefficientWeight v i j) := by
  have hM (i j : Fin (m+1)) :
      Continuous (fun v : EuclideanSpace ℝ (Fin m) =>
        nativeNormalShearMatrix (-v) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (nativeNormalShearMatrix_continuous.comp continuous_neg))
  exact continuous_finset_sum _ (fun i _ =>
    continuous_finset_sum _ (fun j _ =>
      continuous_finset_sum _ (fun k _ =>
        continuous_finset_sum _ (fun l _ => ((hM i k).mul (hM j l)).norm))))

theorem exists_actual_compact_normalized_native_frozen_bounds
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (B : EuclideanSpace ℝ (Fin (m+1)) →
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hB : ContinuousOn B K) (hPos : ∀ x ∈ K,(B x).PosDef) :
    ∃ α Λ L W : ℝ, 0 < α ∧ 0 ≤ Λ ∧ 1 ≤ L ∧ 0 ≤ W ∧
      ∀ x ∈ K,
        let v := nativeFrozenNormalizingShear (B x)
        (∀ i : Fin m,
          nativeNormalShearCongruence v (B x) i.castSucc (Fin.last m) = 0 ∧
          nativeNormalShearCongruence v (B x) (Fin.last m) i.castSucc = 0) ∧
        (∀ i j, ‖nativeNormalShearCongruence v (B x) i j‖ ≤ Λ) ∧
        (∀ ξ : Fin (m+1) → ℝ,
          α * ∑ i, ξ i * ξ i ≤
            ∑ i, ∑ j,nativeNormalShearCongruence v (B x) i j * ξ j * ξ i) ∧
        nativeNormalShearRadiusFactor v ≤ L ∧
        (∑ i : Fin (m+1), ∑ j : Fin (m+1),nativeShearCoefficientWeight v i j) ≤ W := by
  let v := fun x => nativeFrozenNormalizingShear (B x)
  have hv : ContinuousOn v K :=
    nativeFrozenNormalizingShear_continuousOn K B hB
      (fun x hx => (normal_diag_pos (B x) (hPos x hx)).ne')
  let C := fun x => nativeNormalShearCongruence (v x) (B x)
  have hC : ContinuousOn C K := nativeNormalShearCongruence_continuousOn K v B hv hB
  obtain ⟨α,Λ,he⟩ := exists_uniformlyEllipticOn_of_compact_posDef K hK C hC
    (fun x hx => nativeNormalShearCongruence_posDef (v x) (B x) (hPos x hx))
  obtain ⟨LC,hLC⟩ :=
    (hK.image_of_continuousOn
      (nativeNormalShearRadiusFactor_continuous.comp_continuousOn hv)).bddAbove
  obtain ⟨WC,hWC⟩ :=
    (hK.image_of_continuousOn
      (nativeNormalShearTotalWeight_continuous.comp_continuousOn hv)).bddAbove
  refine ⟨α,Λ,max LC 1,max WC 0,he.pos,he.upper_nonneg,
    le_max_right _ _,le_max_right _ _,?_⟩
  intro x hx
  refine ⟨nativeFrozenNormalizingShear_cross (B x) (hPos x hx),?_,?_,?_,?_⟩
  · intro i j
    have h := he.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [C,dotProduct,Matrix.mulVec] using h
  · intro ξ
    have h := he.lower_bound hx (WithLp.toLp 2 ξ)
    have hnorm : ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1)))‖^2 =
        ∑ i, ξ i * ξ i := by
      simpa only [PiLp.toLp_apply,pow_two] using
        EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin (m+1)))
    have hquad : Matrix.toQuadraticForm' (C x) (WithLp.toLp 2 ξ) =
        ∑ i, ∑ j, C x i j * ξ j * ξ i := by
      simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply',dotProduct,Matrix.mulVec,PiLp.toLp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hnorm,hquad] at h
    exact h
  · exact (hLC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · exact (hWC ⟨x,hx,rfl⟩).trans (le_max_left _ _)

end WeightedCalderon.CriticalRegularity
