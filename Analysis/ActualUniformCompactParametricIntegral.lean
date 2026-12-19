module
public import ActualCompactSmoothParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
/-! Actual ambient integrals of a smooth jointly compact family.
The compact index measure, all parameter derivatives and domination are
constructed from the literal support; no derivative/norm certificate.
Codex AI; attributed pinned compact integral parent. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactParametricIntegral
open MeasureTheory Set Filter
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {P Z B : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasureSpace Z] [BorelSpace Z]
  [IsFiniteMeasureOnCompacts (volume : Measure Z)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem actual_compact_index_finite (K : Set Z) (hK : IsCompact K) :
    IsFiniteMeasure (Measure.comap (fun z : K => (z : Z)) volume) := by
  constructor
  exact (Measure.comap_apply_le (fun z : K => (z : Z)) volume
    nullMeasurableSet_univ).trans_lt
      (by simpa using (hK.measure_lt_top (μ := volume)))

theorem actual_contDiff_integral_of_uniform_compact_support
    (K : Set Z) (hK : IsCompact K) (g : P × Z → B)
    (hg : ContDiff ℝ ∞ g)
    (hSupp : ∀ p z, z ∉ K → g (p,z) = 0) :
    ContDiff ℝ ∞ (fun p => ∫ z, g (p,z)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := Measure.comap (fun z : K => (z : Z)) volume
  letI : IsFiniteMeasure μK := actual_compact_index_finite K hK
  have h := actual_contDiff_compact_joint_integral μK
    (fun z : K => (z : Z)) continuous_subtype_val B g hg
  have heq : (fun p => ∫ z : K, g (p,(z : Z)) ∂μK) =
      (fun p => ∫ z, g (p,z)) := by
    funext p
    dsimp only [μK]
    rw [integral_subtype_comap hK.measurableSet (fun z => g (p,z))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hSupp p)
  rw [heq] at h
  exact h

theorem actual_hasFDerivAt_integral_of_uniform_compact_support
    (K : Set Z) (hK : IsCompact K) (g : P × Z → B)
    (hg : ContDiff ℝ ∞ g)
    (hSupp : ∀ p z, z ∉ K → g (p,z) = 0) (p : P) :
    HasFDerivAt (fun q => ∫ z, g (q,z))
      (∫ z, (fderiv ℝ g (p,z)).comp
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z))) p := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := Measure.comap (fun z : K => (z : Z)) volume
  letI : IsFiniteMeasure μK := actual_compact_index_finite K hK
  let D : P × Z → P →L[ℝ] B := fun q =>
    (fderiv ℝ g q).comp ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z))
  have hDzero : ∀ z, z ∉ K → D (p,z) = 0 := by
    intro z hz
    have hconst : (fun q : P => g (q,z)) = fun _ => (0 : B) :=
      funext fun q => hSupp q z hz
    have hp : HasFDerivAt (fun q : P => (q,z))
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z)) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) z p)
    have hd := (hg.differentiable (by simp) (p,z)).hasFDerivAt.comp p hp
    have hz0 : HasFDerivAt (fun q : P => g (q,z)) (0 : P →L[ℝ] B) p := by
      rw [hconst]
      exact hasFDerivAt_const (𝕜 := ℝ) 0 p
    exact hd.unique hz0
  have h := actual_hasFDerivAt_compact_joint_integral μK
    (fun z : K => (z : Z)) continuous_subtype_val B g hg p
  have heq : (fun q => ∫ z : K, g (q,(z : Z)) ∂μK) =
      (fun q => ∫ z, g (q,z)) := by
    funext q
    dsimp only [μK]
    rw [integral_subtype_comap hK.measurableSet (fun z => g (q,z))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hSupp q)
  have hDeq : (∫ z : K, D (p,(z : Z)) ∂μK) = ∫ z, D (p,z) := by
    dsimp only [μK]
    rw [integral_subtype_comap hK.measurableSet (fun z => D (p,z))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hDzero
  change HasFDerivAt (fun q => ∫ z : K, g (q,(z : Z)) ∂μK)
    (∫ z : K, D (p,(z : Z)) ∂μK) p at h
  rw [heq,hDeq] at h
  exact h

theorem actual_contDiff_integral_of_joint_compact_support
    (g : P × Z → B) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun p => ∫ z, g (p,z)) := by
  apply actual_contDiff_integral_of_uniform_compact_support
    (Prod.snd '' tsupport g) (hc.image continuous_snd) g hg
  intro p z hz
  by_contra hn
  exact hz ⟨(p,z),subset_tsupport g hn,rfl⟩

end WeightedCalderon.CompactParametricIntegral
end
