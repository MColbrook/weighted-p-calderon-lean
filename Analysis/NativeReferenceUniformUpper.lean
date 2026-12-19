module

public import SourceChartComponentNorm
public import SmoothDatumDifferenceBudget
public import NativeFullNormalReference
public import ChartDatumTangentialBand
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs

/-! The actual normal reference has a UNIFORM upper range, without a
large-datum premise. Genuine tangent trace-to-centre bounds and actual compact
datum derivative variation prove it from the true local component caps.
This factors the upper half of LargeDatumReferenceRange's accepted proof,
with attribution to its AI author and pinned trace/calculus foundations.
Codex AI. No unknown/reference positivity is asserted. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_normal_reference_uniform_upper {m : ℕ}
    [Fact (0 < m+1)]
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) :
    ∃ Cscale : ℝ, 0 < Cscale ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ amp : ℝ, 0 < amp →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ), 0 < R → R ≤ 1/2 → Cscale*R ≤ amp →
      let P := joinTangentialNormal (z,0)
      P ∈ K →
      (∀ i : Fin (m+1), ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ‖(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x‖ ≤
          (2*Real.sqrt ((m+1 : ℕ) : ℝ))*amp := by
  classical
  obtain ⟨Cf,hCf,hDiff⟩ := exists_actual_smooth_datum_component_difference_budget f hf K hK
  let Cscale : ℝ := Cf+1
  have hCscale : 0 < Cscale := by dsimp only [Cscale]; positivity
  have hCfC : Cf ≤ Cscale := by dsimp only [Cscale]; linarith
  refine ⟨Cscale,hCscale,?_⟩
  intro W H hW hH amp hamp z R hR hRhalf hscale P hPK hCap D
  have hCR : Cf*R ≤ amp :=
    (mul_le_mul_of_nonneg_right hCfC hR.le).trans hscale
  obtain ⟨D1,hD1,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := m+1)
  obtain ⟨θ,hθ,hone,hθ01,_hθD⟩ := hCutoff P R (2*R) hR (by linarith)
  have hθP : θ.toFun P=1 := hone P (mem_closedBall_self hR.le)
  have hCenter (i : Fin (m+1)) (hi : i ≠ Fin.last m) : |PDE.partialDeriv i f P| ≤ amp := by
    apply halfspace_tangential_datum_center_abs_le_of_local_component_bound
      W H hW f hf hH i ?_ (ball P (2*R)) θ hθ hθ01 z hθP amp hamp.le (hCap i)
    intro he
    apply hi
    apply Fin.ext
    simpa [PDE.Common.lastIndex] using congrArg Fin.val he
  have hHi (i : Fin (m+1)) :
      (wkpBaseCoordinateCLM (partialDerivCLM i H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper (m+1))
      (lowerOrderCLM (by omega : 1 ≤ 2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  filter_upwards [nativeH1NormalReferenceField_fullNormal_coordinate_ae D W H (Fin.last m)
    (baseIndex (m+1) 1),ae_all_iff.mpr hHi,ae_all_iff.mpr hCap] with x hx hix hcx hy
  let Qx := (nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x
  have hRow (i : Fin (m+1)) :
      Qx i=if i=Fin.last m then wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x
        else PDE.partialDeriv i f x := by
    change ((nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x) i=_
    rw [hx]
    by_cases hi : i=Fin.last m
    · subst i
      simp only [PiLp.add_apply,PiLp.single_apply,PiLp.toLp_apply,ite_true,add_zero]
      rfl
    · simp only [PiLp.add_apply,PiLp.single_apply,PiLp.toLp_apply,if_neg hi,
        if_neg (Ne.symm hi),zero_add]
      exact hix i
  have hxR : dist x P ≤ R := (mem_ball.mp hy).le
  have hx2 : x ∈ ball P (2*R) := mem_ball.mpr ((mem_ball.mp hy).trans (by linarith only [hR]))
  have hd (i : Fin (m+1)) : |PDE.partialDeriv i f x-PDE.partialDeriv i f P| ≤ Cf*R :=
    (hDiff P hPK i x (hxR.trans (by linarith only [hRhalf]))).trans
      (mul_le_mul_of_nonneg_left hxR hCf.le)
  have hcoord : ∀ i : Fin (m+1),|Qx i| ≤ 2*amp := by
    intro i
    rw [hRow i]
    by_cases hi : i=Fin.last m
    · rw [if_pos hi]
      exact (hcx (Fin.last m) hx2).trans (by linarith only [hamp])
    · rw [if_neg hi]
      calc
        _ = |(PDE.partialDeriv i f x-PDE.partialDeriv i f P)+PDE.partialDeriv i f P| := by
          congr 1
          ring
        _ ≤ |PDE.partialDeriv i f x-PDE.partialDeriv i f P|+|PDE.partialDeriv i f P| :=
          abs_add_le _ _
        _ ≤ Cf*R+amp := add_le_add (hd i) (hCenter i hi)
        _ ≤ _ := by linarith only [hCR]
  have hNorm := euclidean_norm_le_sqrt_card_of_component_bound Qx (2*amp) (by positivity) hcoord
  change ‖Qx‖ ≤ (2*Real.sqrt ((m+1 : ℕ) : ℝ))*amp
  exact hNorm.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
