module

public import SourceChartComponentNorm
public import SmoothDatumDifferenceBudget
public import NativeFullNormalReference
public import ChartDatumTangentialBand
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs

/-! Genuine large-center-datum range of the actual normal-reference field.
Actual tangential trace-to-center comparison supplies its upper datum range;
the true compact smooth-datum difference budget supplies its positive window.
No unknown gradient continuity, numerical datum modulus, reference identity or
ellipticity estimate is assumed. The true H2 graphs, zero trace and local
component amplitudes remain functional inputs, before the source constructor.
This does NOT initialize a small lower set or prove original closure C1-alpha.
Codex AI; reuse attributed actual native component,
smooth/weak derivative, trace-order, ball cutoff and compact jet calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_large_datum_native_reference_annulus {m : ℕ} [Fact (0 < m+1)]
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) :
    ∃ κ Cscale : ℝ,0 < κ ∧ 0 < Cscale ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈ wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (μ : ℝ),0 < μ →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0 < R → R ≤ 1/2 →
      Cscale*R ≤ μ →
      let P := joinTangentialNormal (z,0)
      P ∈ K →
      a*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*R) → |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P R →
        κ*μ ≤ ‖(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x‖ ∧
        ‖(nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x‖ ≤
          (2*Real.sqrt ((m+1 : ℕ) : ℝ))*μ := by
  classical
  obtain ⟨Cf,hCf,hDiff⟩ := exists_actual_smooth_datum_component_difference_budget f hf K hK
  let s : ℝ := Real.sqrt ((m+1 : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  let κ : ℝ := a/(4*s)
  have hκ : 0 < κ := by dsimp only [κ];positivity
  let Cscale : ℝ := Cf+Cf/κ+1
  have hCscale : 0 < Cscale := by dsimp only [Cscale];positivity
  have hCfC : Cf ≤ Cscale := by
    have hh : 0 ≤ Cf/κ := by positivity
    dsimp only [Cscale]
    linarith only [hh]
  have hDivC : Cf/κ ≤ Cscale := by dsimp only [Cscale];linarith only [hCf]
  refine ⟨κ,Cscale,hκ,hCscale,?_⟩
  intro W H hW hH μ hμ z R hR hRhalf hscale P hPK hLarge hCap D
  have hCR : Cf*R ≤ μ :=
    (mul_le_mul_of_nonneg_right hCfC hR.le).trans hscale
  have hCRκ : Cf*R ≤ κ*μ := by
    have hh := (mul_le_mul_of_nonneg_right hDivC hR.le).trans hscale
    have he : Cf/κ*R=(Cf*R)/κ := by ring
    rw [he] at hh
    nlinarith only [(div_le_iff₀ hκ).mp hh]
  obtain ⟨D1,hD1,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := m+1)
  obtain ⟨θ,hθ,hone,hθ01,_hθD⟩ := hCutoff P R (2*R) hR (by linarith)
  have hθP : θ.toFun P=1 := hone P (mem_closedBall_self hR.le)
  have hCenter (i : Fin (m+1)) (hi : i ≠ Fin.last m) : |PDE.partialDeriv i f P| ≤ μ := by
    apply halfspace_tangential_datum_center_abs_le_of_local_component_bound
      W H hW f hf hH i ?_ (ball P (2*R)) θ hθ hθ01 z hθP μ hμ.le (hCap i)
    intro he
    apply hi
    apply Fin.ext
    simpa [PDE.Common.lastIndex] using congrArg Fin.val he
  have hOneLarge : ∃ j : Fin (m+1),
      2*κ*μ < |smoothTangentDatumField f (Fin.last m) P j| := by
    by_contra h
    have hh : ∀ j,|smoothTangentDatumField f (Fin.last m) P j| ≤ 2*κ*μ :=
      fun j => le_of_not_gt (fun hj => h ⟨j,hj⟩)
    have hnorm := euclidean_norm_le_sqrt_card_of_component_bound
      (smoothTangentDatumField f (Fin.last m) P) (2*κ*μ) (by positivity) hh
    have he : Real.sqrt ((m+1 : ℕ) : ℝ)*(2*κ*μ)=a*μ/2 := by
      dsimp only [κ,s]
      field_simp [hs.ne']
      <;> ring
    rw [he] at hnorm
    nlinarith only [hLarge,hnorm,mul_pos ha hμ]
  obtain ⟨j,hj⟩ := hOneLarge
  have hjn : j ≠ Fin.last m := by
    intro he
    subst j
    simp only [smoothTangentDatumField,PiLp.toLp_apply,ite_true,abs_zero] at hj
    have hh : 0 < 2*κ*μ := by positivity
    linarith only [hj,hh]
  have hjLarge : 2*κ*μ < |PDE.partialDeriv j f P| := by
    simpa only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hjn] using hj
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
  have hLower : κ*μ ≤ |Qx j| := by
    rw [hRow j,if_neg hjn]
    have hh : |PDE.partialDeriv j f P| ≤ Cf*R+|PDE.partialDeriv j f x| := by
      calc
        _ = |(PDE.partialDeriv j f P-PDE.partialDeriv j f x)+PDE.partialDeriv j f x| := by
          congr 1
          ring
        _ ≤ |PDE.partialDeriv j f P-PDE.partialDeriv j f x|+|PDE.partialDeriv j f x| :=
          abs_add_le _ _
        _ ≤ _ := by
          have hdj : |PDE.partialDeriv j f P-PDE.partialDeriv j f x| ≤ Cf*R := by
            rw [abs_sub_comm]
            exact hd j
          linarith only [hdj]
    linarith only [hjLarge,hCRκ,hh]
  have hcoord : ∀ i : Fin (m+1),|Qx i| ≤ 2*μ := by
    intro i
    rw [hRow i]
    by_cases hi : i=Fin.last m
    · rw [if_pos hi]
      exact (hcx (Fin.last m) hx2).trans (by linarith only [hμ])
    · rw [if_neg hi]
      calc
        _ = |(PDE.partialDeriv i f x-PDE.partialDeriv i f P)+PDE.partialDeriv i f P| := by
          congr 1
          ring
        _ ≤ |PDE.partialDeriv i f x-PDE.partialDeriv i f P|+|PDE.partialDeriv i f P| :=
          abs_add_le _ _
        _ ≤ Cf*R+μ := add_le_add (hd i) (hCenter i hi)
        _ ≤ _ := by linarith only [hCR]
  have hNorm := euclidean_norm_le_sqrt_card_of_component_bound Qx (2*μ) (by positivity) hcoord
  have hComp : |Qx j| ≤ ‖Qx‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le Qx j
  exact ⟨hLower.trans hComp,by convert! hNorm using 1 <;> ring⟩

end WeightedCalderon.CriticalRegularity
