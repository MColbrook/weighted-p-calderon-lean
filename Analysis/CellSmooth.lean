module

public import CellOrthogonal
public import ParametricSmooth

/-!
# The canonical cell inverse and joint smooth dependence

The inverse uses the definite-integral particular solution and the inverse
of its actual weighted Gram map. Its smooth dependence on slow parameters
is proved from the explicit formula, rather than selected pointwise from
an existence theorem. Every exponent p>1 is retained.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def cellGramEquiv (p : ℝ) (hp : 1 < p) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.ofBijective (cellGramMap p hp)
    ⟨cellGramMap_injective p hp, cellGramMap_surjective p hp⟩

def cellGramContinuousEquiv (p : ℝ) (hp : 1 < p) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (cellGramEquiv p hp).toContinuousLinearEquiv

def cellProjectionCoefficients (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ) : ℝ × ℝ :=
  (cellGramContinuousEquiv p hp).symm (cellMomentAmplitude p hp f, cellMomentPhase p hp f)

def cellNormalized (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f s - ((cellProjectionCoefficients p hp f).1 * wave p hp s +
    (cellProjectionCoefficients p hp f).2 * waveSlope p hp s)

/-- The literal normalized inverse K_cell used in the manuscript. -/
def cellInverse (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) : ℝ → ℝ :=
  cellNormalized p hp (cellParticular p hp F)

theorem cellProjectionCoefficients_spec (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ) :
    cellGramMap p hp (cellProjectionCoefficients p hp f) =
      (cellMomentAmplitude p hp f, cellMomentPhase p hp f) := by
  exact (cellGramContinuousEquiv p hp).apply_symm_apply _

theorem cellNormalized_contDiff (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cellNormalized p hp f) :=
  hf.sub (modeCombination_contDiff p hp _ _)

theorem cellNormalized_moments (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    cellMomentAmplitude p hp (cellNormalized p hp f) = 0 ∧
      cellMomentPhase p hp (cellNormalized p hp f) = 0 := by
  let c := cellProjectionCoefficients p hp f
  let k : ℝ → ℝ := fun s => c.1 * wave p hp s + c.2 * waveSlope p hp s
  have hk : ContDiff ℝ ∞ k := modeCombination_contDiff p hp c.1 c.2
  have hspec := cellProjectionCoefficients_spec p hp f
  rw [cellGramMap_apply] at hspec
  have ha : cellMomentAmplitude p hp k = cellMomentAmplitude p hp f := congrArg Prod.fst hspec
  have hb : cellMomentPhase p hp k = cellMomentPhase p hp f := congrArg Prod.snd hspec
  constructor
  · change cellPairing p hp (wave p hp) (fun s => f s - k s) = 0
    rw [cellPairing_sub_right p hp _ f k (wave_contDiff p hp).continuous hf.continuous hk.continuous]
    change cellMomentAmplitude p hp f - cellMomentAmplitude p hp k = 0
    rw [ha, sub_self]
  · change cellPairing p hp (waveSlope p hp) (fun s => f s - k s) = 0
    rw [cellPairing_sub_right p hp _ f k (waveSlope_contDiff p hp).continuous hf.continuous hk.continuous]
    change cellMomentPhase p hp f - cellMomentPhase p hp k = 0
    rw [hb, sub_self]

theorem cellNormalized_preserves_operator (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    cellOperator p hp (cellNormalized p hp f) s = cellOperator p hp f s := by
  unfold cellNormalized
  rw [cellOperator_sub p hp _ _ hf (modeCombination_contDiff p hp _ _),
    cellOperator_modeCombination, sub_zero]

theorem cellNormalized_periodic (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hfp : Function.Periodic f (profilePeriod p)) :
    Function.Periodic (cellNormalized p hp f) (profilePeriod p) := by
  intro s
  unfold cellNormalized
  rw [hfp s, wave_periodic p hp s, waveSlope_periodic p hp s]

theorem cellInverse_contDiff (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cellInverse p hp F) :=
  cellNormalized_contDiff p hp _ (cellParticular_contDiff p hp F hF)

theorem cellInverse_solves (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (s : ℝ) : cellOperator p hp (cellInverse p hp F) s = F s := by
  rw [cellInverse, cellNormalized_preserves_operator p hp _ (cellParticular_contDiff p hp F hF),
    cellParticular_solves p hp F hF s]

theorem cellInverse_moments (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : cellMomentAmplitude p hp (cellInverse p hp F) = 0 ∧
      cellMomentPhase p hp (cellInverse p hp F) = 0 :=
  cellNormalized_moments p hp _ (cellParticular_contDiff p hp F hF)

theorem cellInverse_periodic (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (ha : cellMomentAmplitude p hp F = 0) (hb : cellMomentPhase p hp F = 0) :
    Function.Periodic (cellInverse p hp F) (profilePeriod p) :=
  cellNormalized_periodic p hp _ (cellParticular_periodic p hp F hF hFp ha hb)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem cellMomentAmplitude_family_contDiff (p : ℝ) (hp : 1 < p) (F : E × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => cellMomentAmplitude p hp (fun s => F (x, s))) := by
  have hG : ContDiff ℝ ∞ (fun z : E × ℝ => cellWeight p hp z.2 * wave p hp z.2 * F z) :=
    (((cellWeight_contDiff p hp).comp contDiff_snd).mul
      ((wave_contDiff p hp).comp contDiff_snd)).mul hF
  exact Parametric.contDiff_intervalIntegral _ hG 0 (profilePeriod p)

theorem cellMomentPhase_family_contDiff (p : ℝ) (hp : 1 < p) (F : E × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => cellMomentPhase p hp (fun s => F (x, s))) := by
  have hG : ContDiff ℝ ∞ (fun z : E × ℝ => cellWeight p hp z.2 * waveSlope p hp z.2 * F z) :=
    (((cellWeight_contDiff p hp).comp contDiff_snd).mul
      ((waveSlope_contDiff p hp).comp contDiff_snd)).mul hF
  exact Parametric.contDiff_intervalIntegral _ hG 0 (profilePeriod p)

theorem cellParticular_family_contDiff (p : ℝ) (hp : 1 < p) (F : E × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : E × ℝ => cellParticular p hp (fun s => F (z.1, s)) z.2) := by
  let G₁ : E × ℝ → ℝ := fun z => cellForcingFirst p hp (fun s => F (z.1, s)) z.2
  let G₂ : E × ℝ → ℝ := fun z => cellForcingSecond p hp (fun s => F (z.1, s)) z.2
  have hG₁ : ContDiff ℝ ∞ G₁ := contDiff_const.mul
    ((((cellWeight_contDiff p hp).comp contDiff_snd).mul
      ((waveSlope_contDiff p hp).comp contDiff_snd)).mul hF)
  have hG₂ : ContDiff ℝ ∞ G₂ := contDiff_const.mul
    ((((cellWeight_contDiff p hp).comp contDiff_snd).mul
      ((wave_contDiff p hp).comp contDiff_snd)).mul hF)
  have h₁ := Parametric.contDiff_primitive G₁ hG₁
  have h₂ := Parametric.contDiff_primitive G₂ hG₂
  exact (h₁.mul ((wave_contDiff p hp).comp contDiff_snd)).add
    (h₂.mul ((waveSlope_contDiff p hp).comp contDiff_snd))

theorem cellProjectionCoefficients_family_contDiff (p : ℝ) (hp : 1 < p) (F : E × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => cellProjectionCoefficients p hp (fun s => F (x, s))) :=
  (cellGramContinuousEquiv p hp).symm.contDiff.comp
    ((cellMomentAmplitude_family_contDiff p hp F hF).prodMk
      (cellMomentPhase_family_contDiff p hp F hF))

/-- Joint C∞ dependence of the actual normalized inverse on every slow
parameter and the periodic variable. This is stronger than pointwise choice. -/
theorem cellInverse_family_contDiff (p : ℝ) (hp : 1 < p) (F : E × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : E × ℝ => cellInverse p hp (fun s => F (z.1, s)) z.2) := by
  let P : E × ℝ → ℝ := fun z => cellParticular p hp (fun s => F (z.1, s)) z.2
  have hP : ContDiff ℝ ∞ P := cellParticular_family_contDiff p hp F hF
  have hC := cellProjectionCoefficients_family_contDiff p hp P hP
  have h₁ := (hC.fst.comp contDiff_fst).mul ((wave_contDiff p hp).comp contDiff_snd)
  have h₂ := (hC.snd.comp contDiff_fst).mul ((waveSlope_contDiff p hp).comp contDiff_snd)
  exact hP.sub (h₁.add h₂)

end

end WeightedCalderon.Profile
