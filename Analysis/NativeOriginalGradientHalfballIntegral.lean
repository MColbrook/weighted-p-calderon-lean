module
public import NativeNormalShearInverseRadius
public import NativeOriginalGradientOscillationAlgebra
public import ActualUniformLocalBoundaryMeanSquare
import Mathlib.Tactic

/-! A genuine physical upper half-ball error of the ORIGINAL weak gradient
is bounded by the actual full-ball errors of the SAME odd/sheared gradient.
The true inverse radius, measure-preserving shear, AE inverse-gradient rows,
finite Cauchy-Schwarz and all local L2 integrability are derived internally.
No physical oscillation/integrability/change-of-variables certificate is input.
Attribution: pinned Mathlib Lp/integral/measure restriction proofs and the
credited PDEAtlas/project actual weak shear/reflection. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_L2_error_square_integrableOn_bounded
    {n : ℕ} {Ω s : Set (EuclideanSpace ℝ (Fin n))}
    (u : DerivLp n 2 Ω) (c : ℝ) (hs : s ⊆ Ω) (hBound : Bornology.IsBounded s) :
    IntegrableOn (fun x => ‖u x-c‖^2) s volume := by
  letI := isFiniteMeasure_domainMeasure_of_isBounded hBound
  have hu : MemLp (fun x => u x) 2 (domainMeasure n s) :=
    (Lp.memLp u).mono_measure (domainMeasure_le hs)
  have hc : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => c) 2 (domainMeasure n s) :=
    memLp_const c
  exact (hu.sub hc).integrable_norm_pow (p := 2) (by norm_num)

theorem native_original_gradient_halfball_integral_error
    {m : ℕ} (v z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (k : Fin (m+1)) (c : Fin (m+1) → ℝ) :
    (∫ x in ball (joinTangentialNormal (z,0)) (r/nativeNormalShearRadiusFactor v),
      ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x -
        ∑ j : Fin (m+1),c j * nativeNormalShearMatrix (-v) j k‖^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
    (∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2) *
      ∑ j : Fin (m+1), ∫ y in ball (joinTangentialNormal (z,0)) r,
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (nativeOddH10 (nativeNormalShearH10 v U)) y - c j‖^2 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let P := joinTangentialNormal (z,0)
  let s := ball P (r/nativeNormalShearRadiusFactor v)
  let E := nativeNormalPointShear v ⁻¹' s
  let q := wkpCoordinateCLM (singleDerivIndex (m+1) k)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  let W := nativeOddH10 (nativeNormalShearH10 v U)
  let qnew := fun j : Fin (m+1) => wkpCoordinateCLM (singleDerivIndex (m+1) j) W
  let cPhys := ∑ j : Fin (m+1),c j * nativeNormalShearMatrix (-v) j k
  let C := ∑ j : Fin (m+1),nativeNormalShearMatrix (-v) j k ^ 2
  let f := fun x => ‖q x-cPhys‖^2
  let g := fun y => C * ∑ j : Fin (m+1),‖qnew j y-c j‖^2
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hE : MeasurableSet E := hs.preimage (nativeNormalPointShear v).continuous.measurable
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hEball : E ∩ HalfSpace.upper (m+1) ⊆ ball P r := by
    intro y hy
    have hyHeight : 0 < y (Fin.last m) := by
      simpa only [HalfSpace.upper,mem_ofPred_eq,hlast] using hy.2
    have hSyHeight : 0 ≤ nativeNormalPointShear v y (Fin.last m) := by
      rw [nativeNormalPointShear_height]
      exact hyHeight.le
    have hSmall : nativeNormalPointShear v y ∈
        ball P (r/nativeNormalShearRadiusFactor (-v)) := by
      rw [nativeNormalShearRadiusFactor_neg]
      exact hy.1
    have hh := nativeNormalPointShear_maps_closed_halfball (-v) z hr
      (nativeNormalPointShear v y) ⟨hSyHeight,hSmall⟩
    simpa only [nativeNormalPointShear_neg_apply_apply] using hh.2
  have hμ : (domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict E ≤
      volume.restrict (ball P r) := by
    simp only [domainMeasure,Measure.restrict_restrict hE]
    exact Measure.restrict_mono hEball le_rfl
  have hMP : MeasurePreserving (nativeNormalPointShear v)
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict E)
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict s) :=
    (nativeNormalPointShear_measurePreserving_upper v).restrict_preimage (s := s) hs
  have hEmb : MeasurableEmbedding (nativeNormalPointShear v) :=
    (nativeNormalPointShear v).toHomeomorph.measurableEmbedding
  have hTrans := hMP.integral_comp hEmb f
  have hIold : IntegrableOn f s (domainMeasure (m+1) (HalfSpace.upper (m+1))) := by
    have hh := actual_L2_error_square_integrableOn_bounded q cPhys
      (inter_subset_right : s ∩ HalfSpace.upper (m+1) ⊆ HalfSpace.upper (m+1))
      (isBounded_ball.subset (inter_subset_left :
        s ∩ HalfSpace.upper (m+1) ⊆ s))
    change Integrable f ((volume.restrict (HalfSpace.upper (m+1))).restrict s)
    rw [Measure.restrict_restrict hs]
    exact hh
  have hIcomp := hMP.integrable_comp_of_integrable hIold
  have hInew (j : Fin (m+1)) : IntegrableOn
      (fun y => ‖qnew j y-c j‖^2) (ball P r) volume :=
    actual_L2_error_square_integrableOn_bounded (qnew j) (c j)
      (Set.subset_univ _) isBounded_ball
  have hG : IntegrableOn g (ball P r) volume := by
    exact (integrable_finset_sum Finset.univ (fun j _ => hInew j)).const_mul C
  have hGpre : Integrable g
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict E) := by
    have hG' : Integrable g (volume.restrict (ball P r)) := hG
    exact hG'.mono_measure hμ
  have hError :
      ∀ᵐ y ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict E,
        f (nativeNormalPointShear v y) ≤ g y :=
    ae_restrict_of_ae (nativeNormalShearH10_original_gradient_error_ae v U k c)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ᵐ[volume.restrict (ball P r)] g :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change (∫ x in s,f x ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
    C * ∑ j : Fin (m+1), ∫ y in ball P r, ‖qnew j y-c j‖^2
  calc
    _ = ∫ y in E,f (nativeNormalPointShear v y)
        ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) := hTrans.symm
    _ ≤ ∫ y in E,g y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)) :=
      integral_mono_ae hIcomp hGpre hError
    _ ≤ ∫ y in ball P r,g y := integral_mono_measure hμ hg hG
    _ = _ := by
      change (∫ y in ball P r,C * ∑ j : Fin (m+1),‖qnew j y-c j‖^2) = _
      rw [integral_const_mul,integral_finset_sum Finset.univ (fun j _ => hInew j)]

end WeightedCalderon.CriticalRegularity
