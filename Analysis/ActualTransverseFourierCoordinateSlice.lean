module
public import ActualTransverseFourierCoordinateDirections
public import ActualTransverseFourierDifferentialSymbol
/-! Literal compact original coordinate slices and their true derivatives.
The original compact function is retained throughout, before Fourier transform.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem actual_abstract_fderiv_point
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L x) (v : E) : fderiv ℝ f x v = L v :=
  DFunLike.congr_fun h.fderiv v

def actualProductCoordinateSlice (m : ℕ) (f : Space (2+m) → ℂ)
    (a : Space 1) : Space 1 × Space m → ℂ :=
  fun q => f ((actualProductCoordinateSplit m).symm ((a,q.1),q.2))

theorem actualProductCoordinateSlice_contDiff
    (m : ℕ) (f : Space (2+m) → ℂ) (hf : ContDiff ℝ ∞ f) (a : Space 1) :
    ContDiff ℝ ∞ (actualProductCoordinateSlice m f a) := by
  have h := hf.comp (actualProductCoordinateSplit m).symm.contDiff
  have hi : ContDiff ℝ ∞ (fun q : Space 1 × Space m => ((a,q.1),q.2)) :=
    ((show ContDiff ℝ ∞ (fun _ : Space 1 × Space m => a) from contDiff_const).prodMk
      contDiff_fst).prodMk contDiff_snd
  have hh := h.comp hi
  unfold actualProductCoordinateSlice
  simpa only [Function.comp_def] using hh

theorem actualProductCoordinateSlice_hasCompactSupport
    (m : ℕ) (f : Space (2+m) → ℂ) (hc : HasCompactSupport f) (a : Space 1) :
    HasCompactSupport (actualProductCoordinateSlice m f a) := by
  let F : (Space 1 × Space 1) × Space m → ℂ :=
    fun q => f ((actualProductCoordinateSplit m).symm q)
  have hcF : HasCompactSupport F :=
    hc.comp_isClosedEmbedding (actualProductCoordinateSplit m).symm.toHomeomorph.isClosedEmbedding
  let p : (Space 1 × Space 1) × Space m → Space 1 × Space m := fun q => (q.1.2,q.2)
  have hp : Continuous p := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  apply HasCompactSupport.intro (hcF.image hp)
  intro q hq
  by_contra hn
  exact hq ⟨((a,q.1),q.2),subset_tsupport F hn,rfl⟩

theorem actualProductCoordinateSlice_fderiv
    (m : ℕ) (f : Space (2+m) → ℂ) (hf : ContDiff ℝ ∞ f)
    (a : Space 1) (q v : Space 1 × Space m) :
    fderiv ℝ (actualProductCoordinateSlice m f a) q v =
      fderiv ℝ f ((actualProductCoordinateSplit m).symm ((a,q.1),q.2))
        ((actualProductCoordinateSplit m).symm ((0,v.1),v.2)) := by
  let J : (Space 1 × Space m) →L[ℝ] (Space 1 × Space 1) × Space m :=
    ((0 : (Space 1 × Space m) →L[ℝ] Space 1).prod
      (ContinuousLinearMap.fst ℝ (Space 1) (Space m))).prod
        (ContinuousLinearMap.snd ℝ (Space 1) (Space m))
  have hp : HasFDerivAt (fun r : Space 1 × Space m => ((a,r.1),r.2)) J q :=
    ((hasFDerivAt_const (𝕜 := ℝ) a q).prodMk
      (ContinuousLinearMap.fst ℝ (Space 1) (Space m)).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ (Space 1) (Space m)).hasFDerivAt
  have hjoin := (actualProductCoordinateSplit m).symm.toContinuousLinearMap.hasFDerivAt.comp q hp
  have h := (hf.differentiable (by simp)
    ((actualProductCoordinateSplit m).symm ((a,q.1),q.2))).hasFDerivAt.comp q hjoin
  have hv := actual_abstract_fderiv_point h v
  unfold actualProductCoordinateSlice
  simpa only [actualProductCoordinateSlice,Function.comp_def,J,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',ContinuousLinearEquiv.coe_coe] using hv

theorem actualProductCoordinateSlice_second
    (m : ℕ) (f : Space (2+m) → ℂ) (hf : ContDiff ℝ ∞ f)
    (a : Space 1) (q v w : Space 1 × Space m) :
    fderiv ℝ (fun r => fderiv ℝ (actualProductCoordinateSlice m f a) r v) q w =
      fderiv ℝ (fun x => fderiv ℝ f x
          ((actualProductCoordinateSplit m).symm ((0,v.1),v.2)))
        ((actualProductCoordinateSplit m).symm ((a,q.1),q.2))
        ((actualProductCoordinateSplit m).symm ((0,w.1),w.2)) := by
  let V : Space (2+m) := (actualProductCoordinateSplit m).symm ((0,v.1),v.2)
  have hdf : ContDiff ℝ ∞ (fun x => fderiv ℝ f x V) :=
    (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have heq : (fun r => fderiv ℝ (actualProductCoordinateSlice m f a) r v) =
      actualProductCoordinateSlice m (fun x => fderiv ℝ f x V) a :=
    funext fun r => actualProductCoordinateSlice_fderiv m f hf a r v
  rw [heq]
  exact actualProductCoordinateSlice_fderiv m _ hdf a q w

end WeightedCalderon.TransverseFourier
end
