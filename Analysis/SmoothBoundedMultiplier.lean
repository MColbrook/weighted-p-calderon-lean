module

public import CompactSmoothSobolevBounds
public import PDE.Spaces.Sobolev.Calculus.Product.WholeSpaceMultiplier

/-!
# Actual whole-space W^{k,∞} coefficients from bounded classical derivatives

The construction uses the PDEAtlas weak-derivative graph constructor. Every
row is identified with the genuine classical derivative, and its L∞ norm is
proved from a pointwise derivative bound. It therefore supplies the actual
coefficient space required by the existing Sobolev multiplier theorem.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Sobolev
open SobolevSpace.GraphSpace

variable {n k : ℕ}

theorem exists_wholeTopSobolev_of_bound
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ a : DerivIndex n k, ∀ x,
      |iteratedCoordinateDerivative a.toList f x| ≤ D) :
    ∃ A : WkpSpaceOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n)),
      (∀ a : DerivIndex n k,
        ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
          =ᵐ[volume] iteratedCoordinateDerivative a.toList f) ∧
      ‖A‖ ≤ D := by
  classical
  have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
  have hmem (a : DerivIndex n k) :
      MemLp (PDE.iteratedPartialDeriv a.toList f) (⊤ : ℝ≥0∞)
        (SobolevSpace.domainMeasure n (Set.univ : Set (Space n))) := by
    apply memLp_top_of_bound
      (PDE.contDiff_top_iteratedPartialDeriv hf' a.toList).continuous.aestronglyMeasurable D
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, ← iteratedCoordinateDerivative_eq_atlas] using hb a x
  let A := mkWkpSpaceOnOfContDiffMemLp (n := n) (k := k) (p := (⊤ : ℝ≥0∞))
    (Ω := (Set.univ : Set (Space n))) f hf' hmem
  have hrows (a : DerivIndex n k) :
      ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
        =ᵐ[volume] iteratedCoordinateDerivative a.toList f := by
    simpa only [iteratedCoordinateDerivative_eq_atlas, SobolevSpace.domainMeasure,
      Measure.restrict_univ] using
      mkWkpSpaceOnOfContDiffMemLp_apply_ae (n := n) (k := k) (p := (⊤ : ℝ≥0∞))
        (Ω := (Set.univ : Set (Space n))) f hf' hmem a
  have hrowBound (a : DerivIndex n k) :
      ‖(A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a‖ ≤ D := by
    let v := (A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a
    have hbnd : ∀ᵐ x ∂volume, ‖v x‖ ≤ D := by
      filter_upwards [hrows a] with x hx
      simpa only [v, hx, Real.norm_eq_abs] using hb a x
    have he : eLpNorm v (⊤ : ℝ≥0∞) volume ≤ ENNReal.ofReal D := by
      have hvm : AEStronglyMeasurable (v : Space n → ℝ) volume := by
        simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ] using
          (Lp.memLp v).aestronglyMeasurable
      rw [eLpNorm_exponent_top hvm]
      exact eLpNormEssSup_le_of_ae_bound hbnd
    have he' : (eLpNorm v (⊤ : ℝ≥0∞) volume).toReal ≤ D := by
      have ht := (ENNReal.toReal_le_toReal
        (lt_of_le_of_lt he ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr he
      simpa only [ENNReal.toReal_ofReal hD] using ht
    simpa only [v, Lp.norm_def, SobolevSpace.domainMeasure, Measure.restrict_univ] using he'
  refine ⟨A, hrows, ?_⟩
  haveI : Nonempty (DerivIndex n k) := ⟨baseIndex n k⟩
  change ‖A.val‖ ≤ D
  rw [PiLp.norm_eq_ciSup]
  exact ciSup_le hrowBound

theorem coordinateDerivative_smul_argument (i : Fin n) (h : ℝ)
    (f : Space n → ℝ) (hf : Differentiable ℝ f) (x : Space n) :
    coordinateDerivative i (fun y => f (h • y)) x = h * coordinateDerivative i f (h • x) := by
  have hd : HasFDerivAt (fun y : Space n => f (h • y))
      ((fderiv ℝ f (h • x)).comp (h • ContinuousLinearMap.id ℝ (Space n))) x :=
    (hf (h • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul h)
  unfold coordinateDerivative
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

theorem iteratedCoordinateDerivative_smul_argument (w : List (Fin n)) (h : ℝ)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    iteratedCoordinateDerivative w (fun y => f (h • y)) =
      fun x => h ^ w.length * iteratedCoordinateDerivative w f (h • x) := by
  induction w with
  | nil => simp only [iteratedCoordinateDerivative, List.length_nil, pow_zero, one_mul]
  | cons i w ih =>
    rw [iteratedCoordinateDerivative, ih]
    funext x
    have hiter := iteratedCoordinateDerivative_contDiff w f hf
    have hsmul : ContDiff ℝ ∞ (fun x : Space n => h • x) :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => h)).smul contDiff_id
    have hdiff : DifferentiableAt ℝ (fun x : Space n => iteratedCoordinateDerivative w f (h • x)) x := by
      simpa only [Function.comp_def] using (hiter.comp hsmul).differentiable (by simp) x
    rw [coordinateDerivative_const_mul i (h ^ w.length)
      (fun x => iteratedCoordinateDerivative w f (h • x)) x hdiff,
      coordinateDerivative_smul_argument i h _ (hiter.differentiable (by simp)) x]
    simp only [List.length_cons, pow_succ, iteratedCoordinateDerivative]
    ring

/-- Rescaling a globally bounded scaled derivative budget gives an actual
whole-space W^{k,∞} coefficient with a norm bound independent of h. -/
theorem exists_rescaled_wholeTopSobolev_of_scaled_bound
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (h D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ a : DerivIndex n k, ∀ x,
      |h| ^ a.toList.length * |iteratedCoordinateDerivative a.toList f x| ≤ D) :
    ∃ A : WkpSpaceOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n)),
      (∀ a : DerivIndex n k,
        ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a : Space n → ℝ)
          =ᵐ[volume] iteratedCoordinateDerivative a.toList (fun x => f (h • x))) ∧
      ‖A‖ ≤ D := by
  have hsmul : ContDiff ℝ ∞ (fun x : Space n => h • x) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => h)).smul contDiff_id
  apply exists_wholeTopSobolev_of_bound _ (hf.comp hsmul) D hD
  intro a x
  change |iteratedCoordinateDerivative a.toList (fun y => f (h • y)) x| ≤ D
  rw [iteratedCoordinateDerivative_smul_argument a.toList h f hf]
  simpa only [abs_mul, abs_pow] using hb a (h • x)

end WeightedCalderon.Profile
